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

public import Papers.arxiv_2510_09589.LLWInvariants

import Mathlib.Tactic.Linarith

/-!
# Critical Block, Good Sets, Case 2, and Structural Properties 1–2 of LLW

Formalizes the critical job and maximal consecutive uninterrupted block `S`, Definition 1
(`def:goodset`), Proposition 1 (`main.tex:271–283`), Case 2 (`main.tex:434–455`), Property 1
(`prop:1`, `main.tex:299–313`), Property 2 (`prop:h`, `main.tex:315–343`), and the reusable
interruption-chain and pigeonhole bound for the competitive analysis of `LLW` in Section 3 of
Amouzandeh et al. (`arXiv:2510.09589`).

## Main definitions

* `Papers.arxiv_2510_09589.criticalJob`: a critical job achieving `llwSchedule`'s weighted
  makespan.
* `Papers.arxiv_2510_09589.criticalBlock`: the maximal set `S` of jobs running consecutively
  without interruption and ending with `criticalJob`.
* `Papers.arxiv_2510_09589.IsGoodSetFor`, `Papers.arxiv_2510_09589.IsGoodSet`: Definition 1
  (`def:goodset`).
* `Papers.arxiv_2510_09589.IsCounterexample`, `Papers.arxiv_2510_09589.IsMinimalCounterexample`,
  `Papers.arxiv_2510_09589.CriticalIsLightest`: minimal counterexample predicates for Case 1.

## Main results

* `Papers.arxiv_2510_09589.llw_le_of_isGoodSet` and
  `Papers.arxiv_2510_09589.isGoodSet_of_lightest_and_start_ge`: Proposition 1.
* `Papers.arxiv_2510_09589.llw_le_R_opt_of_not_lightest`: Case 2 (`main.tex:434–455`).
* `Papers.arxiv_2510_09589.property_one`: Property 1 (`prop:1`, `main.tex:299–313`).
* `Papers.arxiv_2510_09589.property_h`: Property 2 (`prop:h`, `main.tex:315–343`).
* `Papers.arxiv_2510_09589.llw_le_R_opt_of_interruption_chain_ge_k`: pigeonhole bound eliminating
  chains of at least `|S|` consecutive interruptions before `blockStart`.
-/

public section

namespace Papers.arxiv_2510_09589

/-! ### Critical Job and Maximal Consecutive Block `S` (`main.tex:254–258`) -/

/-- Every run in `llwSchedule I hI` has strictly positive duration (`r.start < r.stop`). -/
theorem llw_run_start_lt_stop {I : Instance} (hI : I.IsUnit)
    (k : Fin (llwSchedule I hI).runs.length) :
    ((llwSchedule I hI).runs[k]).start < ((llwSchedule I hI).runs[k]).stop := by
  by_cases hc : ((llwSchedule I hI).runs[k]).completed = true
  · have h := ((llwSchedule I hI).runs[k]).stop_eq_start_add_one hI hc
    linarith
  · have hfalse : ((llwSchedule I hI).runs[k]).completed = false := by
      cases h : ((llwSchedule I hI).runs[k]).completed <;> simp_all
    exact (llw_interrupted_spec hI k hfalse).2.1

/-- A critical job `c` achieving `(llwSchedule I hI).weightedMakespan`. -/
noncomputable def criticalJob (I : Instance) (hI : I.IsUnit) : Fin I.n :=
  Classical.choose (llwSchedule I hI).exists_eq_weightedMakespan

/-- Defining property of `criticalJob`: `w_c · C_c = (llwSchedule I hI).weightedMakespan`. -/
theorem criticalJob_spec (I : Instance) (hI : I.IsUnit) :
    (I.jobs (criticalJob I hI)).weight * (llwSchedule I hI).completionTime (criticalJob I hI) =
      (llwSchedule I hI).weightedMakespan :=
  Classical.choose_spec (llwSchedule I hI).exists_eq_weightedMakespan

/-- Index `m` begins a contiguous suffix of completing runs ending at `criticalJob I hI`. -/
def IsContigSuffix (I : Instance) (hI : I.IsUnit) (m : ℕ) : Prop :=
  let S := llwSchedule I hI
  let ic := S.completionIdx (criticalJob I hI)
  m ≤ ic.val ∧
  (∀ p (hp : p < S.runs.length), m ≤ p → p ≤ ic.val → (S.runs[p]'hp).completed = true) ∧
  (∀ p (hp1 : p + 1 < S.runs.length), m ≤ p → p < ic.val →
    (S.runs[p]'(by omega)).stop = (S.runs[p + 1]'hp1).start)

private theorem isContigSuffix_completionIdx (I : Instance) (hI : I.IsUnit) :
    IsContigSuffix I hI ((llwSchedule I hI).completionIdx (criticalJob I hI)).val := by
  refine ⟨le_rfl, ?_, fun p _ h1 h2 ↦ by omega⟩
  intro p hp h1 h2
  have hpeq : p = ((llwSchedule I hI).completionIdx (criticalJob I hI)).val := by omega
  have hspec := ((llwSchedule I hI).completionIdx_spec (criticalJob I hI)).2
  simpa [Fin.getElem_fin, hpeq] using hspec

/-- Smallest run index of the maximal consecutive block `S` ending at `criticalJob I hI`. -/
noncomputable def blockStartIdx (I : Instance) (hI : I.IsUnit) : ℕ := by
  classical
  exact Nat.find (⟨_, isContigSuffix_completionIdx I hI⟩ : ∃ m, IsContigSuffix I hI m)

/-- `blockStartIdx I hI` satisfies `IsContigSuffix`. -/
theorem blockStartIdx_spec (I : Instance) (hI : I.IsUnit) :
    IsContigSuffix I hI (blockStartIdx I hI) := by
  classical
  exact Nat.find_spec (⟨_, isContigSuffix_completionIdx I hI⟩ : ∃ m, IsContigSuffix I hI m)

/-- Minimality of `blockStartIdx I hI`: no smaller index satisfies `IsContigSuffix`. -/
theorem blockStartIdx_min (I : Instance) (hI : I.IsUnit) {m : ℕ}
    (hm : IsContigSuffix I hI m) : blockStartIdx I hI ≤ m := by
  classical
  exact Nat.find_min' (⟨_, isContigSuffix_completionIdx I hI⟩ : ∃ m, IsContigSuffix I hI m) hm

/-- `blockStartIdx I hI` is strictly less than `(llwSchedule I hI).runs.length`. -/
theorem blockStartIdx_lt_length (I : Instance) (hI : I.IsUnit) :
    blockStartIdx I hI < (llwSchedule I hI).runs.length :=
  lt_of_le_of_lt (blockStartIdx_spec I hI).1
    ((llwSchedule I hI).completionIdx (criticalJob I hI)).isLt

/-- Number of jobs `k = |S|` in the maximal consecutive block `S`. -/
noncomputable def blockLen (I : Instance) (hI : I.IsUnit) : ℕ :=
  ((llwSchedule I hI).completionIdx (criticalJob I hI)).val + 1 - blockStartIdx I hI

/-- `1 ≤ blockLen I hI`. -/
theorem one_le_blockLen (I : Instance) (hI : I.IsUnit) : 1 ≤ blockLen I hI := by
  have hle := (blockStartIdx_spec I hI).1
  unfold blockLen
  omega

/-- The `i`-th run index in the critical block `S` (`0 ≤ i < blockLen I hI`). -/
noncomputable def blockRunIdx (I : Instance) (hI : I.IsUnit) (i : Fin (blockLen I hI)) :
    Fin (llwSchedule I hI).runs.length :=
  ⟨blockStartIdx I hI + i.val, by
    have hle := (blockStartIdx_spec I hI).1
    have hlt := ((llwSchedule I hI).completionIdx (criticalJob I hI)).isLt
    have hi := i.isLt
    unfold blockLen at hi
    omega⟩

/-- The `i`-th job in the critical block `S` (`0 ≤ i < blockLen I hI`). -/
noncomputable def blockJob (I : Instance) (hI : I.IsUnit) (i : Fin (blockLen I hI)) : Fin I.n :=
  ((llwSchedule I hI).runs[blockRunIdx I hI i]).job

/-- The maximal set `S` of jobs running consecutively without interruption ending at
`criticalJob I hI`. -/
noncomputable def criticalBlock (I : Instance) (hI : I.IsUnit) : Finset (Fin I.n) :=
  Finset.univ.image (blockJob I hI)

/-- Start time `s₁` of the first job in the critical block `S`. -/
noncomputable def blockStart (I : Instance) (hI : I.IsUnit) : ℝ :=
  ((llwSchedule I hI).runs[blockStartIdx I hI]'(blockStartIdx_lt_length I hI)).start

/-- `blockStart I hI` equals the start time of run `blockStartIdx I hI`. -/
theorem blockStart_eq (I : Instance) (hI : I.IsUnit) :
    blockStart I hI =
      ((llwSchedule I hI).runs[blockStartIdx I hI]'(blockStartIdx_lt_length I hI)).start := by
  rfl

/-- First job (job 1 in the paper's numbering) of the critical block `S`. -/
noncomputable def blockFirst (I : Instance) (hI : I.IsUnit) : Fin I.n :=
  blockJob I hI ⟨0, one_le_blockLen I hI⟩

/-- `blockFirst I hI` equals the `0`-th job in `criticalBlock I hI`. -/
theorem blockFirst_eq (I : Instance) (hI : I.IsUnit) :
    blockFirst I hI = blockJob I hI ⟨0, one_le_blockLen I hI⟩ := by
  rfl

/-- `blockStart I hI` is nonnegative. -/
theorem blockStart_nonneg (I : Instance) (hI : I.IsUnit) : 0 ≤ blockStart I hI :=
  ((llwSchedule I hI).runs[blockStartIdx I hI]'(blockStartIdx_lt_length I hI)).start_nonneg

/-- Every run inside `S` is a completing run. -/
theorem blockRunIdx_completed (I : Instance) (hI : I.IsUnit) (i : Fin (blockLen I hI)) :
    ((llwSchedule I hI).runs[blockRunIdx I hI i]).completed = true := by
  have hspec := (blockStartIdx_spec I hI).2.1
  have hi := i.isLt
  unfold blockLen at hi
  exact hspec (blockRunIdx I hI i).val (blockRunIdx I hI i).isLt
    (by unfold blockRunIdx; dsimp only; omega)
    (by unfold blockRunIdx; dsimp only; omega)

/-- The completing run index of `blockJob I hI i` is `blockRunIdx I hI i`. -/
theorem completionIdx_blockJob (I : Instance) (hI : I.IsUnit) (i : Fin (blockLen I hI)) :
    (llwSchedule I hI).completionIdx (blockJob I hI i) = blockRunIdx I hI i :=
  ((llwSchedule I hI).completionIdx_eq_of (k := blockRunIdx I hI i) rfl
    (blockRunIdx_completed I hI i)).symm

/-- `blockJob I hI` is injective. -/
theorem blockJob_injective (I : Instance) (hI : I.IsUnit) :
    Function.Injective (blockJob I hI) := by
  intro a b hab
  have hidx := congrArg (llwSchedule I hI).completionIdx hab
  rw [completionIdx_blockJob, completionIdx_blockJob] at hidx
  have hval := congrArg Fin.val hidx
  unfold blockRunIdx at hval
  dsimp only at hval
  exact Fin.ext (by omega)

/-- The cardinality of `criticalBlock I hI` equals `blockLen I hI`. -/
theorem criticalBlock_card (I : Instance) (hI : I.IsUnit) :
    (criticalBlock I hI).card = blockLen I hI := by
  unfold criticalBlock
  rw [Finset.card_image_of_injective _ (blockJob_injective I hI), Finset.card_univ,
    Fintype.card_fin]

/-- `1 ≤ (criticalBlock I hI).card`. -/
theorem one_le_criticalBlock_card (I : Instance) (hI : I.IsUnit) :
    1 ≤ (criticalBlock I hI).card := by
  rw [criticalBlock_card]; exact one_le_blockLen I hI

/-- `criticalBlock I hI` is nonempty. -/
theorem criticalBlock_nonempty (I : Instance) (hI : I.IsUnit) :
    (criticalBlock I hI).Nonempty :=
  Finset.card_pos.mp (one_le_criticalBlock_card I hI)

/-- Every job `blockJob I hI i` starts at `blockStart I hI + i`. -/
theorem finalStart_blockJob (I : Instance) (hI : I.IsUnit) (i : Fin (blockLen I hI)) :
    (llwSchedule I hI).finalStart (blockJob I hI i) = blockStart I hI + (i.val : ℝ) := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    have hss := (llwSchedule I hI).start_stop_eq_of_completed
      (k := blockRunIdx I hI ⟨0, hm⟩) (j := blockJob I hI ⟨0, hm⟩) rfl
      (blockRunIdx_completed I hI ⟨0, hm⟩)
    rw [← hss.1]
    simp only [Nat.cast_zero, add_zero]
    unfold blockStart blockRunIdx
    simp
  | succ m' ih =>
    have hm' : m' < blockLen I hI := by omega
    have hprev := ih hm'
    have hss_prev := (llwSchedule I hI).start_stop_eq_of_completed
      (k := blockRunIdx I hI ⟨m', hm'⟩) (j := blockJob I hI ⟨m', hm'⟩) rfl
      (blockRunIdx_completed I hI ⟨m', hm'⟩)
    have hss_cur := (llwSchedule I hI).start_stop_eq_of_completed
      (k := blockRunIdx I hI ⟨m' + 1, hm⟩) (j := blockJob I hI ⟨m' + 1, hm⟩) rfl
      (blockRunIdx_completed I hI ⟨m' + 1, hm⟩)
    have hstop_eq : ((llwSchedule I hI).runs[blockRunIdx I hI ⟨m', hm'⟩]).stop =
        ((llwSchedule I hI).runs[blockRunIdx I hI ⟨m' + 1, hm⟩]).start := by
      have hspec := (blockStartIdx_spec I hI).2.2
      have hlen : blockLen I hI =
          ((llwSchedule I hI).completionIdx (criticalJob I hI)).val + 1 - blockStartIdx I hI := rfl
      have hle := (blockStartIdx_spec I hI).1
      have hlt_run : blockStartIdx I hI + m' + 1 < (llwSchedule I hI).runs.length :=
        (blockRunIdx I hI ⟨m' + 1, hm⟩).isLt
      have h := hspec (blockStartIdx I hI + m') hlt_run (by omega) (by omega)
      simpa [blockRunIdx, Fin.getElem_fin, Nat.add_assoc] using h
    have hcomp_prev : (llwSchedule I hI).completionTime (blockJob I hI ⟨m', hm'⟩) =
        (llwSchedule I hI).finalStart (blockJob I hI ⟨m', hm'⟩) + 1 :=
      (llwSchedule I hI).completionTime_eq_unit hI _
    rw [← hss_cur.1, ← hstop_eq, hss_prev.2, hcomp_prev, hprev]
    push_cast
    ring

/-- Every job `blockJob I hI i` completes at `blockStart I hI + i + 1`. -/
theorem completionTime_blockJob (I : Instance) (hI : I.IsUnit) (i : Fin (blockLen I hI)) :
    (llwSchedule I hI).completionTime (blockJob I hI i) = blockStart I hI + (i.val : ℝ) + 1 := by
  rw [(llwSchedule I hI).completionTime_eq_unit hI, finalStart_blockJob]

/-- `blockFirst I hI` belongs to `criticalBlock I hI` and starts at `blockStart I hI`. -/
theorem blockFirst_mem (I : Instance) (hI : I.IsUnit) :
    blockFirst I hI ∈ criticalBlock I hI :=
  Finset.mem_image.mpr ⟨⟨0, one_le_blockLen I hI⟩, Finset.mem_univ _, rfl⟩

/-- `blockFirst I hI` has final start time `blockStart I hI`. -/
theorem finalStart_blockFirst (I : Instance) (hI : I.IsUnit) :
    (llwSchedule I hI).finalStart (blockFirst I hI) = blockStart I hI := by
  unfold blockFirst
  rw [finalStart_blockJob]
  simp

/-- The last job in `criticalBlock I hI` is `criticalJob I hI`. -/
theorem blockJob_last (I : Instance) (hI : I.IsUnit) :
    blockJob I hI ⟨blockLen I hI - 1, by have := one_le_blockLen I hI; omega⟩ =
      criticalJob I hI := by
  have hidx : blockRunIdx I hI ⟨blockLen I hI - 1, by have := one_le_blockLen I hI; omega⟩ =
      (llwSchedule I hI).completionIdx (criticalJob I hI) := by
    apply Fin.ext
    unfold blockRunIdx blockLen
    dsimp only
    have hle := (blockStartIdx_spec I hI).1
    omega
  unfold blockJob
  have hget : (llwSchedule I hI).runs[blockRunIdx I hI
      ⟨blockLen I hI - 1, by have := one_le_blockLen I hI; omega⟩] =
      (llwSchedule I hI).runs[(llwSchedule I hI).completionIdx (criticalJob I hI)] := by
    congr 1
  rw [hget]
  exact ((llwSchedule I hI).completionIdx_spec (criticalJob I hI)).1

/-- `criticalJob I hI` belongs to `criticalBlock I hI`. -/
theorem criticalJob_mem_criticalBlock (I : Instance) (hI : I.IsUnit) :
    criticalJob I hI ∈ criticalBlock I hI :=
  Finset.mem_image.mpr
    ⟨⟨blockLen I hI - 1, by have := one_le_blockLen I hI; omega⟩, Finset.mem_univ _,
      blockJob_last I hI⟩

/-- Completion time of `criticalJob I hI` equals `blockStart I hI + (criticalBlock I hI).card`. -/
theorem completionTime_criticalJob (I : Instance) (hI : I.IsUnit) :
    (llwSchedule I hI).completionTime (criticalJob I hI) =
      blockStart I hI + ((criticalBlock I hI).card : ℝ) := by
  rw [← blockJob_last I hI, completionTime_blockJob, criticalBlock_card]
  have h1 := one_le_blockLen I hI
  have hcast : ((blockLen I hI - 1 : ℕ) : ℝ) + 1 = (blockLen I hI : ℝ) := by
    rw [Nat.cast_sub h1]; simp
  linarith

/-- Weighted makespan of LLW equals `w_c · (s₁ + k)`. -/
theorem llw_weightedMakespan_eq_block (I : Instance) (hI : I.IsUnit) :
    (llwSchedule I hI).weightedMakespan =
      (I.jobs (criticalJob I hI)).weight *
        (blockStart I hI + ((criticalBlock I hI).card : ℝ)) := by
  rw [← criticalJob_spec I hI, completionTime_criticalJob]

/-- Membership in `criticalBlock I hI` is characterized by completing run index in
`[blockStartIdx, completionIdx criticalJob]`. -/
theorem mem_criticalBlock_iff (I : Instance) (hI : I.IsUnit) (j : Fin I.n) :
    j ∈ criticalBlock I hI ↔
      blockStartIdx I hI ≤ ((llwSchedule I hI).completionIdx j).val ∧
      ((llwSchedule I hI).completionIdx j).val ≤
        ((llwSchedule I hI).completionIdx (criticalJob I hI)).val := by
  constructor
  · intro hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    rw [completionIdx_blockJob]
    have hi := i.isLt
    have hle := (blockStartIdx_spec I hI).1
    unfold blockRunIdx blockLen at *
    dsimp only
    omega
  · rintro ⟨h1, h2⟩
    have hle := (blockStartIdx_spec I hI).1
    let idx : Fin (blockLen I hI) :=
      ⟨((llwSchedule I hI).completionIdx j).val - blockStartIdx I hI, by
        unfold blockLen; omega⟩
    have hrun : blockRunIdx I hI idx = (llwSchedule I hI).completionIdx j := by
      apply Fin.ext
      unfold blockRunIdx idx
      dsimp only
      omega
    refine Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, ?_⟩
    unfold blockJob
    have hget : (llwSchedule I hI).runs[blockRunIdx I hI idx] =
        (llwSchedule I hI).runs[(llwSchedule I hI).completionIdx j] := by
      congr 1
    rw [hget]
    exact ((llwSchedule I hI).completionIdx_spec j).1

/-- Every job in `criticalBlock I hI` starts at `≥ blockStart I hI` and completes at
`≤ completionTime (criticalJob I hI)`. -/
theorem criticalBlock_bounds {I : Instance} (hI : I.IsUnit) {j : Fin I.n}
    (hj : j ∈ criticalBlock I hI) :
    blockStart I hI ≤ (llwSchedule I hI).finalStart j ∧
      (llwSchedule I hI).completionTime j ≤
        (llwSchedule I hI).completionTime (criticalJob I hI) := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
  rw [finalStart_blockJob, completionTime_blockJob, completionTime_criticalJob, criticalBlock_card]
  have hi : (i.val : ℝ) + 1 ≤ (blockLen I hI : ℝ) := by exact_mod_cast i.isLt
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]

/-- Any job starting at `≥ blockStart I hI` and completing at `≤ completionTime (criticalJob I hI)`
belongs to `criticalBlock I hI`. -/
theorem mem_criticalBlock_of_bounds {I : Instance} (hI : I.IsUnit) {j : Fin I.n}
    (hstart : blockStart I hI ≤ (llwSchedule I hI).finalStart j)
    (hcomp : (llwSchedule I hI).completionTime j ≤
      (llwSchedule I hI).completionTime (criticalJob I hI)) :
    j ∈ criticalBlock I hI := by
  rw [mem_criticalBlock_iff]
  constructor
  · by_contra hlt
    push Not at hlt
    have hstep := (llwSchedule I hI).stop_le_start_of_lt
      (a := (llwSchedule I hI).completionIdx j)
      (b := ⟨blockStartIdx I hI, blockStartIdx_lt_length I hI⟩)
      (by change ((llwSchedule I hI).completionIdx j).val < blockStartIdx I hI; omega)
    rw [← (llwSchedule I hI).completionTime_eq_getElem j] at hstep
    have hce := (llwSchedule I hI).completionTime_eq_unit hI j
    change (llwSchedule I hI).completionTime j ≤ blockStart I hI at hstep
    linarith
  · by_contra hgt
    push Not at hgt
    have hstep := (llwSchedule I hI).stop_le_start_of_lt
      (a := (llwSchedule I hI).completionIdx (criticalJob I hI))
      (b := (llwSchedule I hI).completionIdx j)
      (by change ((llwSchedule I hI).completionIdx (criticalJob I hI)).val <
        ((llwSchedule I hI).completionIdx j).val; omega)
    rw [← (llwSchedule I hI).completionTime_eq_getElem (criticalJob I hI),
      ← (llwSchedule I hI).finalStart_eq_getElem j] at hstep
    have hce := (llwSchedule I hI).completionTime_eq_unit hI j
    linarith

/-- **No completion at `s₁`** (first claim of Property 1): no job completes at time
`blockStart I hI`. -/
theorem no_completion_at_blockStart (I : Instance) (hI : I.IsUnit) :
    ∀ j : Fin I.n, (llwSchedule I hI).completionTime j ≠ blockStart I hI := by
  intro j hjeq
  let S := llwSchedule I hI
  have hlenS : S.runs.length = (llwSchedule I hI).runs.length := rfl
  let bs : Fin S.runs.length := ⟨blockStartIdx I hI, blockStartIdx_lt_length I hI⟩
  let p := S.completionIdx j
  have hp_lt : p.val < blockStartIdx I hI := by
    by_contra hge
    push Not at hge
    have hle : blockStart I hI ≤ S.finalStart j := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · have hget : S.runs[p] = S.runs[bs] := by
          congr 1; exact Fin.ext heq.symm
        rw [S.finalStart_eq_getElem j, hget]; exact le_rfl
      · have hstep := S.stop_le_start_of_lt (a := bs) (b := p) hlt
        rw [← S.finalStart_eq_getElem j] at hstep
        have hlt_s := llw_run_start_lt_stop hI bs
        change blockStart I hI < _ at hlt_s
        linarith
    have hce := S.completionTime_eq_unit hI j
    linarith
  have hpos : 0 < blockStartIdx I hI := by omega
  let q : Fin S.runs.length := ⟨blockStartIdx I hI - 1, by
    have := blockStartIdx_lt_length I hI; omega⟩
  have hpq : p = q := by
    apply Fin.ext
    by_contra hne
    have hlt_pq : p < q := by
      change p.val < blockStartIdx I hI - 1
      change p.val ≠ blockStartIdx I hI - 1 at hne
      omega
    have hstep1 := S.stop_le_start_of_lt hlt_pq
    have hstep2 := S.stop_le_start_of_lt (a := q) (b := bs)
      (by change blockStartIdx I hI - 1 < blockStartIdx I hI; omega)
    have hlt_q := llw_run_start_lt_stop hI q
    rw [← S.completionTime_eq_getElem j] at hstep1
    change (S.runs[q]).stop ≤ blockStart I hI at hstep2
    linarith
  have hq_comp : (S.runs[q]).completed = true := by
    rw [← hpq]; exact (S.completionIdx_spec j).2
  have hq_stop : (S.runs[q]).stop = blockStart I hI := by
    rw [← hpq, ← S.completionTime_eq_getElem j]; exact hjeq
  have hcontig : IsContigSuffix I hI (blockStartIdx I hI - 1) := by
    have hspec := blockStartIdx_spec I hI
    have hspec1 : blockStartIdx I hI ≤ ((llwSchedule I hI).completionIdx (criticalJob I hI)).val :=
      hspec.1
    refine ⟨by omega, ?_, ?_⟩
    · intro m hm hm1 hm2
      by_cases hmq : m = blockStartIdx I hI - 1
      · simpa [q, Fin.getElem_fin, hmq] using hq_comp
      · exact hspec.2.1 m hm (by omega) hm2
    · intro m hm1 hge hlt
      by_cases hmq : m = blockStartIdx I hI - 1
      · have hm_next : m + 1 = blockStartIdx I hI := by omega
        have hl : (S.runs[m]'(by omega)).stop = (S.runs[q]).stop := by
          simp [q, Fin.getElem_fin, hmq]
        have hr : (S.runs[m + 1]'hm1).start = blockStart I hI := by
          simp [S, blockStart, hm_next]
        rw [hl, hr, hq_stop]
      · exact hspec.2.2 m hm1 (by omega) hlt
  have hmin := blockStartIdx_min I hI hcontig
  omega

/-- Any job completing strictly before `criticalJob` and not in `criticalBlock` completes
strictly before `blockStart I hI`. -/
theorem completionTime_lt_blockStart_of_not_mem {I : Instance} (hI : I.IsUnit) {j : Fin I.n}
    (hnot : j ∉ criticalBlock I hI)
    (hle : (llwSchedule I hI).completionTime j ≤
      (llwSchedule I hI).completionTime (criticalJob I hI)) :
    (llwSchedule I hI).completionTime j < blockStart I hI := by
  let bs : Fin (llwSchedule I hI).runs.length :=
    ⟨blockStartIdx I hI, blockStartIdx_lt_length I hI⟩
  have hlt_start : (llwSchedule I hI).finalStart j < blockStart I hI := by
    by_contra hge
    push Not at hge
    exact hnot (mem_criticalBlock_of_bounds hI hge hle)
  have hidx_lt : ((llwSchedule I hI).completionIdx j).val < blockStartIdx I hI := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · have hget : (llwSchedule I hI).runs[(llwSchedule I hI).completionIdx j] =
          (llwSchedule I hI).runs[bs] := by
        congr 1; exact Fin.ext heq.symm
      have : (llwSchedule I hI).finalStart j = blockStart I hI := by
        rw [(llwSchedule I hI).finalStart_eq_getElem j, hget]; rfl
      linarith
    · have hstep := (llwSchedule I hI).stop_le_start_of_lt
        (a := bs) (b := (llwSchedule I hI).completionIdx j) hlt
      rw [← (llwSchedule I hI).finalStart_eq_getElem j] at hstep
      have hlt_s := llw_run_start_lt_stop hI bs
      change blockStart I hI < _ at hlt_s
      linarith
  have hstep := (llwSchedule I hI).stop_le_start_of_lt
    (a := (llwSchedule I hI).completionIdx j) (b := bs) hidx_lt
  rw [← (llwSchedule I hI).completionTime_eq_getElem j] at hstep
  change (llwSchedule I hI).completionTime j ≤ blockStart I hI at hstep
  exact lt_of_le_of_ne hstep (no_completion_at_blockStart I hI j)

/-! ### Definition 1 (`def:goodset`) and Proposition 1 (`main.tex:271–283`) -/

/-- **Definition 1** (`arXiv:2510.09589`, Section 3, `def:goodset`): relative to a schedule `S_opt`
of `I`, the critical block `S = criticalBlock I hI` is *good* if `S_opt` starts some job `j₁ ∈ S`
at time `t* ≥ (s₁ + k)/R - k` and completes some job `j₂` at least as heavy as the critical job at
time `t* + k` or later. -/
@[expose] def IsGoodSetFor (I : Instance) (hI : I.IsUnit) (S_opt : Schedule I) : Prop :=
  ∃ j₁ ∈ criticalBlock I hI,
    (blockStart I hI + ((criticalBlock I hI).card : ℝ)) / R - ((criticalBlock I hI).card : ℝ) ≤
      S_opt.finalStart j₁ ∧
    ∃ j₂ : Fin I.n,
      (I.jobs (criticalJob I hI)).weight ≤ (I.jobs j₂).weight ∧
      S_opt.finalStart j₁ + ((criticalBlock I hI).card : ℝ) ≤ S_opt.completionTime j₂

/-- The critical block `S` is *good* if `IsGoodSetFor I hI S_opt` holds for some optimal schedule
`S_opt` of `I`. -/
@[expose] def IsGoodSet (I : Instance) (hI : I.IsUnit) : Prop :=
  ∃ S_opt : Schedule I, S_opt.weightedMakespan = opt I ∧ IsGoodSetFor I hI S_opt

/-- The critical job is a lightest job in `criticalBlock I hI` (Case 1 condition). -/
@[expose] def CriticalIsLightest (I : Instance) (hI : I.IsUnit) : Prop :=
  ∀ j ∈ criticalBlock I hI, (I.jobs (criticalJob I hI)).weight ≤ (I.jobs j).weight

/-- **Proposition 1, Part 1** (`main.tex:275`): if `S` is good for a schedule `S_opt`, then
`(llwSchedule I hI).weightedMakespan ≤ R * S_opt.weightedMakespan`. -/
theorem llw_le_of_isGoodSetFor {I : Instance} (hI : I.IsUnit) {S_opt : Schedule I}
    (hgood : IsGoodSetFor I hI S_opt) :
    (llwSchedule I hI).weightedMakespan ≤ R * S_opt.weightedMakespan := by
  obtain ⟨j₁, _, ht_ge, j₂, hw_ge, hc_ge⟩ := hgood
  have hwc_pos : 0 < (I.jobs (criticalJob I hI)).weight := (I.jobs (criticalJob I hI)).weight_pos
  have hR_pos : 0 < R := R_pos
  have hcomp_ge : (blockStart I hI + ((criticalBlock I hI).card : ℝ)) / R ≤
      S_opt.completionTime j₂ := by linarith
  have hnonneg : 0 ≤ (blockStart I hI + ((criticalBlock I hI).card : ℝ)) / R := by
    apply div_nonneg
    · linarith [blockStart_nonneg I hI, Nat.cast_nonneg (α := ℝ) (criticalBlock I hI).card]
    · exact hR_pos.le
  have hmul_le : (I.jobs (criticalJob I hI)).weight *
      ((blockStart I hI + ((criticalBlock I hI).card : ℝ)) / R) ≤ S_opt.weightedMakespan :=
    le_trans (mul_le_mul hw_ge hcomp_ge hnonneg (I.jobs j₂).weight_pos.le)
      (S_opt.le_weightedMakespan j₂)
  rw [llw_weightedMakespan_eq_block]
  have hRmul := mul_le_mul_of_nonneg_left hmul_le hR_pos.le
  have hcancel : R * ((I.jobs (criticalJob I hI)).weight *
      ((blockStart I hI + ((criticalBlock I hI).card : ℝ)) / R)) =
      (I.jobs (criticalJob I hI)).weight *
        (blockStart I hI + ((criticalBlock I hI).card : ℝ)) := by
    have hRne : R ≠ 0 := hR_pos.ne'
    calc R * ((I.jobs (criticalJob I hI)).weight *
            ((blockStart I hI + ((criticalBlock I hI).card : ℝ)) / R))
        = (I.jobs (criticalJob I hI)).weight *
            (R * ((blockStart I hI + ((criticalBlock I hI).card : ℝ)) / R)) := by ring
      _ = (I.jobs (criticalJob I hI)).weight *
            (blockStart I hI + ((criticalBlock I hI).card : ℝ)) := by
          rw [mul_div_cancel₀ _ hRne]
  linarith

/-- **Proposition 1, Part 1** (`main.tex:275`): if `S` is good, then LLW achieves competitive ratio
at most `R` on `I`. -/
theorem llw_le_of_isGoodSet {I : Instance} (hI : I.IsUnit) (hgood : IsGoodSet I hI) :
    (llw.run I hI).weightedMakespan ≤ R * opt I := by
  obtain ⟨S_opt, hopt, hgood_for⟩ := hgood
  rw [llw_run, ← hopt]
  exact llw_le_of_isGoodSetFor hI hgood_for

/-- **Proposition 1, Part 2** (`main.tex:276`): if the critical job is lightest in `S` and `S_opt`
starts every job in `S` at or after `(s₁ + k)/R - k`, then `S` is good for `S_opt`. -/
theorem isGoodSetFor_of_lightest_and_start_ge {I : Instance} (hI : I.IsUnit)
    (hlight : CriticalIsLightest I hI) {S_opt : Schedule I}
    (hstart : ∀ j ∈ criticalBlock I hI,
      (blockStart I hI + ((criticalBlock I hI).card : ℝ)) / R - ((criticalBlock I hI).card : ℝ) ≤
        S_opt.finalStart j) :
    IsGoodSetFor I hI S_opt := by
  have hne := criticalBlock_nonempty I hI
  obtain ⟨j₁, hj₁S, hj₁min⟩ :=
    (criticalBlock I hI).exists_mem_eq_inf' hne (fun j ↦ S_opt.finalStart j)
  have hle_all : ∀ j ∈ criticalBlock I hI, S_opt.finalStart j₁ ≤ S_opt.finalStart j := by
    intro j hj
    rw [← hj₁min]
    exact Finset.inf'_le _ hj
  obtain ⟨j₂, hj₂S, hj₂comp⟩ :=
    S_opt.exists_completion_ge_card_add hI hne (t₀ := S_opt.finalStart j₁) hle_all
  exact ⟨j₁, hj₁S, hstart j₁ hj₁S, j₂, hlight j₂ hj₂S, hj₂comp⟩

/-- **Proposition 1, Part 2** (`main.tex:276`): if the critical job is lightest in `S` and some
optimal schedule starts all jobs in `S` at or after `(s₁ + k)/R - k`, then `S` is good. -/
theorem isGoodSet_of_lightest_and_start_ge {I : Instance} (hI : I.IsUnit)
    (hlight : CriticalIsLightest I hI) {S_opt : Schedule I} (hopt : S_opt.weightedMakespan = opt I)
    (hstart : ∀ j ∈ criticalBlock I hI,
      (blockStart I hI + ((criticalBlock I hI).card : ℝ)) / R - ((criticalBlock I hI).card : ℝ) ≤
        S_opt.finalStart j) :
    IsGoodSet I hI :=
  ⟨S_opt, hopt, isGoodSetFor_of_lightest_and_start_ge hI hlight hstart⟩

/-- Non-vacuity witness for `IsGoodSet` on a concrete nontrivial two-job unit instance where both
jobs arrive at `0` with weights `1` and `2`. -/
theorem isGoodSet_nonvacuous :
    ∃ (I : Instance) (hI : I.IsUnit), 2 ≤ I.n ∧ IsGoodSet I hI := by
  let I : Instance :=
    { n := 2
      nonempty := by decide
      jobs
        | ⟨0, _⟩ => ⟨0, 1, 1, le_rfl, zero_le_one, zero_lt_one⟩
        | ⟨1, _⟩ => ⟨0, 1, 2, le_rfl, zero_le_one, by norm_num⟩ }
  have hI : I.IsUnit := by
    rw [Instance.isUnit_iff]; intro j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  refine ⟨I, hI, le_rfl, ?_⟩
  obtain ⟨S_opt, hopt⟩ := exists_opt_schedule I
  have hfirst_le : blockStart I hI = 0 := by
    apply le_antisymm _ (blockStart_nonneg I hI)
    by_contra hpos
    push Not at hpos
    have hlt0 : (0 : ℝ) < (llwSchedule I hI).completionTime (blockFirst I hI) := by
      rw [(llwSchedule I hI).completionTime_eq_unit hI, finalStart_blockFirst]
      linarith
    have hrel0 : (I.jobs (blockFirst I hI)).release = 0 := by
      match h : blockFirst I hI with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hstart_eq : (I.jobs (blockFirst I hI)).release = blockStart I hI := by
      let bs : Fin (llwSchedule I hI).runs.length :=
        ⟨blockStartIdx I hI, blockStartIdx_lt_length I hI⟩
      have h := llw_start_eq_release_of_no_completion hI bs (no_completion_at_blockStart I hI)
      have hjob : ((llwSchedule I hI).runs[bs]).job = blockFirst I hI := by
        unfold blockFirst blockJob blockRunIdx; simp [bs]
      rw [hjob] at h
      exact h
    linarith
  refine ⟨S_opt, hopt, ?_⟩
  have hne := criticalBlock_nonempty I hI
  obtain ⟨j₁, hj₁S, hj₁min⟩ :=
    (criticalBlock I hI).exists_mem_eq_inf' hne (fun j ↦ S_opt.finalStart j)
  have hle_all : ∀ j ∈ criticalBlock I hI, S_opt.finalStart j₁ ≤ S_opt.finalStart j := by
    intro j hj; rw [← hj₁min]; exact Finset.inf'_le _ hj
  have hthresh : (blockStart I hI + ((criticalBlock I hI).card : ℝ)) / R -
      ((criticalBlock I hI).card : ℝ) ≤ 0 := by
    rw [hfirst_le, zero_add, sub_nonpos, div_le_iff₀ R_pos]
    have hcard_pos : (0 : ℝ) < (criticalBlock I hI).card := by
      exact_mod_cast one_le_criticalBlock_card I hI
    nlinarith [one_lt_R]
  have hcard_le2 : (criticalBlock I hI).card ≤ 2 :=
    le_trans (Finset.card_le_univ _) (by simp [I])
  have hlight : CriticalIsLightest I hI := by
    intro j hj
    by_cases h1 : (I.jobs (criticalJob I hI)).weight ≤ (I.jobs j).weight
    · exact h1
    · exfalso
      push Not at h1
      have hwc : (I.jobs (criticalJob I hI)).weight = 2 := by
        match hc : criticalJob I hI with
        | ⟨0, _⟩ =>
          exfalso; rw [hc] at h1
          match j with | ⟨0, _⟩ => simp [I] at h1 | ⟨1, _⟩ => simp [I] at h1
        | ⟨1, _⟩ => rfl
      have hwj : (I.jobs j).weight = 1 := by
        match j with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => exfalso; rw [hwc] at h1; norm_num [I] at h1
      have hj_lt_c : (llwSchedule I hI).finalStart j <
          (llwSchedule I hI).finalStart (criticalJob I hI) := by
        have hb := criticalBlock_bounds hI hj
        have hc_eq := (llwSchedule I hI).completionTime_eq_unit hI (criticalJob I hI)
        have hj_eq := (llwSchedule I hI).completionTime_eq_unit hI j
        have hne_jc : j ≠ criticalJob I hI := fun h ↦ by rw [h, hwc] at hwj; norm_num at hwj
        rcases (llwSchedule I hI).pairwise_nonoverlap hne_jc with hlt | hgt
        · linarith
        · linarith
      have hrel_c : (I.jobs (criticalJob I hI)).release = 0 := by
        match hc : criticalJob I hI with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      have hheav := llw_heaviest_at_start hI ((llwSchedule I hI).completionIdx j)
        (i := criticalJob I hI)
        (by rw [← (llwSchedule I hI).finalStart_eq_getElem j, hrel_c]
            exact (llwSchedule I hI).finalStart_nonneg j)
        (by rw [← (llwSchedule I hI).finalStart_eq_getElem j,
              (llwSchedule I hI).completionTime_eq_unit hI]
            linarith)
      rw [((llwSchedule I hI).completionIdx_spec j).1] at hheav
      linarith
  exact isGoodSetFor_of_lightest_and_start_ge hI hlight
    (fun j _ ↦ le_trans hthresh (S_opt.finalStart_nonneg j))

/-! ### Case 2: Critical Job Is Not Lightest in `S` (`main.tex:434–455`) -/

/-- **Case 2** (`arXiv:2510.09589`, Section 3, `main.tex:434–455`): whenever `criticalJob I hI` is
not a lightest job in `criticalBlock I hI`, LLW achieves ratio at most `R` unconditionally (without
assuming minimality). -/
theorem llw_le_R_opt_of_not_lightest {I : Instance} (hI : I.IsUnit)
    (hnot : ¬ CriticalIsLightest I hI) :
    (llwSchedule I hI).weightedMakespan ≤ R * opt I := by
  classical
  let L := blockLen I hI
  let c := criticalJob I hI
  let lighter : Finset (Fin L) :=
    Finset.univ.filter fun i ↦ (I.jobs (blockJob I hI i)).weight < (I.jobs c).weight
  have hlighter_ne : lighter.Nonempty := by
    unfold CriticalIsLightest at hnot
    push Not at hnot
    obtain ⟨j, hjS, hwt⟩ := hnot
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hjS
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩
  let i₀ : Fin L := lighter.max' hlighter_ne
  have hi₀_mem : i₀ ∈ lighter := Finset.max'_mem lighter hlighter_ne
  have hi₀_wt : (I.jobs (blockJob I hI i₀)).weight < (I.jobs c).weight :=
    (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_lt : i₀.val + 1 < L := by
    have hlt := i₀.isLt
    by_contra hge
    have heq : i₀ = ⟨L - 1, by have := one_le_blockLen I hI; omega⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [heq, blockJob_last I hI] at hi₀_wt
    exact lt_irrefl _ hi₀_wt
  let j₀ := blockJob I hI i₀
  let s₀ := (llwSchedule I hI).finalStart j₀
  have hs₀_eq : s₀ = blockStart I hI + (i₀.val : ℝ) := finalStart_blockJob I hI i₀
  have hs₀_nonneg : 0 ≤ s₀ := (llwSchedule I hI).finalStart_nonneg j₀
  let S' : Finset (Fin I.n) :=
    (Finset.univ.filter fun i : Fin L ↦ i₀ < i).image (blockJob I hI)
  let k' : ℕ := L - (i₀.val + 1)
  have hk'_pos : 1 ≤ k' := by omega
  have hS'_card : S'.card = k' := by
    rw [Finset.card_image_of_injective _ (blockJob_injective I hI)]
    have hbi : (Finset.univ.filter fun i : Fin L ↦ i₀ < i).card = k' := by
      have hbij : (Finset.univ.filter fun i : Fin L ↦ i₀ < i) =
          (Finset.Ioo i₀.val L).attach.image
            (fun x ↦ (⟨x.1, (Finset.mem_Ioo.mp x.2).2⟩ : Fin L)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Ioo]
        constructor
        · intro hi; exact ⟨i.val, ⟨hi, i.isLt⟩, rfl⟩
        · rintro ⟨v, ⟨hv1, _⟩, rfl⟩; exact hv1
      rw [hbij, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Nat.card_Ioo]
        change L - (i₀.val + 1) = k'
        rfl
      · intro a b hab
        exact Subtype.ext (congrArg Fin.val hab)
    exact hbi
  have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by rw [hS'_card]; omega)
  have hS'_wt : ∀ j ∈ S', (I.jobs c).weight ≤ (I.jobs j).weight := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hi_gt : i₀ < i := (Finset.mem_filter.mp hi).2
    by_contra hlt
    push Not at hlt
    have hi_in : i ∈ lighter := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    exact not_le_of_gt hi_gt (Finset.le_max' lighter i hi_in)
  have hS'_rel : ∀ j ∈ S', s₀ < (I.jobs j).release ∧ lwPhaseEnd s₀ ≤ (I.jobs j).release := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hi_gt : i₀ < i := (Finset.mem_filter.mp hi).2
    have hunc : s₀ < (llwSchedule I hI).completionTime (blockJob I hI i) := by
      rw [completionTime_blockJob, hs₀_eq]
      have : (i₀.val : ℝ) < (i.val : ℝ) := by exact_mod_cast hi_gt
      linarith
    have hwt : (I.jobs j₀).weight < (I.jobs (blockJob I hI i)).weight :=
      lt_of_lt_of_le hi₀_wt (hS'_wt _ hj)
    exact llw_uninterrupted_no_heavier hI hunc hwt
  have hllw_eq : (llwSchedule I hI).weightedMakespan =
      (I.jobs c).weight * (s₀ + (k' : ℝ) + 1) := by
    rw [llw_weightedMakespan_eq_block, criticalBlock_card, hs₀_eq]
    have hcast : (i₀.val : ℝ) + (k' : ℝ) + 1 = (L : ℝ) := by
      have : i₀.val + k' + 1 = L := by omega
      exact_mod_cast this
    congr 1
    linarith
  have hwc_pos : 0 < (I.jobs c).weight := (I.jobs c).weight_pos
  have hk'_ge1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_pos
  by_cases hs₀_ge : llwThreshold ≤ s₀
  · -- When `s₀ ≥ llwThreshold`, `opt ≥ w_c · (s₀ + k')` already gives ratio `≤ R`.
    have hopt_ge := mul_add_card_le_opt hI hS'_ne (w₀ := (I.jobs c).weight) (t₀ := s₀)
      hwc_pos.le hS'_wt (fun j hj ↦ (hS'_rel j hj).1.le)
    rw [hS'_card] at hopt_ge
    have hbound : s₀ + (k' : ℝ) + 1 ≤ R * (s₀ + (k' : ℝ)) := by
      have hth := llwThreshold_mul_R_sub_one
      have h1 : (R - 1) * (s₀ + (k' : ℝ)) ≥ (R - 1) * (llwThreshold + 1) := by
        nlinarith [one_lt_R]
      linarith
    rw [hllw_eq]
    have h1 := mul_le_mul_of_nonneg_left hbound hwc_pos.le
    have h2 := mul_le_mul_of_nonneg_left hopt_ge R_pos.le
    linarith
  · -- When `s₀ < llwThreshold`, every job in `S'` arrives at `≥ lwPhaseEnd s₀ = (s₀ + 2)/R - 1`.
    have hopt_ge := mul_add_card_le_opt hI hS'_ne (w₀ := (I.jobs c).weight) (t₀ := lwPhaseEnd s₀)
      hwc_pos.le hS'_wt (fun j hj ↦ (hS'_rel j hj).2)
    rw [hS'_card] at hopt_ge
    have hbound : s₀ + (k' : ℝ) + 1 ≤ R * (lwPhaseEnd s₀ + (k' : ℝ)) := by
      have hmul := R_mul_lwPhaseEnd_add_one s₀
      have hdiff : R * (lwPhaseEnd s₀ + (k' : ℝ)) - (s₀ + (k' : ℝ) + 1) =
          (R - 1) * ((k' : ℝ) - 1) := by
        linarith
      have hnonneg : 0 ≤ (R - 1) * ((k' : ℝ) - 1) :=
        mul_nonneg (by linarith [one_lt_R]) (by linarith)
      linarith
    rw [hllw_eq]
    have h1 := mul_le_mul_of_nonneg_left hbound hwc_pos.le
    have h2 := mul_le_mul_of_nonneg_left hopt_ge R_pos.le
    linarith

/-! ### Property 1 (`prop:1`, `main.tex:299–313`) -/

/-- **Property 1** (`arXiv:2510.09589`, Section 3, `prop:1`):
1. No job completes at time `blockStart I hI`.
2. The first job `blockFirst I hI` in `S` arrives at time `blockStart I hI`.
3. Every job `j ∈ S` arriving strictly before `blockStart I hI` has weight at most that of
   `blockFirst I hI`. -/
theorem property_one (I : Instance) (hI : I.IsUnit) :
    (∀ j : Fin I.n, (llwSchedule I hI).completionTime j ≠ blockStart I hI) ∧
    (I.jobs (blockFirst I hI)).release = blockStart I hI ∧
    (∀ j ∈ criticalBlock I hI, (I.jobs j).release < blockStart I hI →
      (I.jobs j).weight ≤ (I.jobs (blockFirst I hI)).weight) := by
  have hnoc := no_completion_at_blockStart I hI
  let bs : Fin (llwSchedule I hI).runs.length :=
    ⟨blockStartIdx I hI, blockStartIdx_lt_length I hI⟩
  have hidx0 : (llwSchedule I hI).completionIdx (blockFirst I hI) = bs := by
    unfold blockFirst
    rw [completionIdx_blockJob]
    apply Fin.ext
    unfold blockRunIdx; simp [bs]
  have hjob : ((llwSchedule I hI).runs[bs]).job = blockFirst I hI := by
    have hget : (llwSchedule I hI).runs[bs] =
        (llwSchedule I hI).runs[(llwSchedule I hI).completionIdx (blockFirst I hI)] := by
      congr 1; exact hidx0.symm
    rw [hget]
    exact ((llwSchedule I hI).completionIdx_spec (blockFirst I hI)).1
  have hrel1 : (I.jobs (blockFirst I hI)).release = blockStart I hI := by
    have h := llw_start_eq_release_of_no_completion hI bs hnoc
    rw [hjob] at h
    exact h
  refine ⟨hnoc, hrel1, ?_⟩
  intro j hjS hjrel
  have hb := criticalBlock_bounds hI hjS
  have hcomp_gt : blockStart I hI < (llwSchedule I hI).completionTime j := by
    rw [(llwSchedule I hI).completionTime_eq_unit hI]; linarith
  have hheav := llw_heaviest_at_start hI bs (i := j) hjrel.le hcomp_gt
  rwa [hjob] at hheav

/-! ### Minimal Counterexample Predicates (`main.tex:293–297`) -/

/-- A unit-job instance `I` is a counterexample to `R`-competitiveness of `LLW` if
`R * opt I < (llwSchedule I hI).weightedMakespan`. -/
@[expose] def IsCounterexample (I : Instance) (hI : I.IsUnit) : Prop :=
  R * opt I < (llwSchedule I hI).weightedMakespan

/-- Characterization of `IsCounterexample`. -/
theorem isCounterexample_iff (I : Instance) (hI : I.IsUnit) :
    IsCounterexample I hI ↔ R * opt I < (llwSchedule I hI).weightedMakespan :=
  Iff.rfl

/-- A minimal counterexample has the smallest number of jobs among all counterexamples. -/
@[expose] def IsMinimalCounterexample (I : Instance) (hI : I.IsUnit) : Prop :=
  IsCounterexample I hI ∧ ∀ (I' : Instance) (hI' : I'.IsUnit),
    IsCounterexample I' hI' → I.n ≤ I'.n

/-- If any counterexample exists, then a minimal counterexample exists (well-ordering of `ℕ`). -/
theorem exists_minimal_counterexample (hex : ∃ (I : Instance) (hI : I.IsUnit),
    IsCounterexample I hI) :
    ∃ (I : Instance) (hI : I.IsUnit), IsMinimalCounterexample I hI := by
  classical
  have hnat : ∃ n : ℕ, ∃ (I : Instance) (hI : I.IsUnit), I.n = n ∧ IsCounterexample I hI := by
    obtain ⟨I, hI, hce⟩ := hex
    exact ⟨I.n, I, hI, rfl, hce⟩
  let n₀ := Nat.find hnat
  obtain ⟨I, hI, hIn, hce⟩ := Nat.find_spec hnat
  refine ⟨I, hI, hce, fun I' hI' hce' ↦ ?_⟩
  rw [hIn]
  exact Nat.find_min' hnat ⟨I', hI', rfl, hce'⟩

/-! ### Property 2 (`prop:h`, `main.tex:315–343`) -/

/-- **Property 2** (`arXiv:2510.09589`, Section 3, `prop:h`): in any counterexample where the
critical job is lightest in `S`:
1. Some job `h ∈ S` (`h ≠ blockFirst`) was interrupted immediately before `blockStart`, i.e., at
   run `blockStartIdx - 1`, with `R - 1 < blockStart < llwThreshold`.
2. In every optimal schedule `S_opt`, some job `j* ∈ S` (`j* ≠ blockFirst`) starts strictly before
   `(s₁ + k)/R - k`.
3. `k · (R - 1) < blockStart` and `2 ≤ k ≤ 7`. -/
theorem property_h {I : Instance} (hI : I.IsUnit) (hce : IsCounterexample I hI)
    (hlight : CriticalIsLightest I hI) :
    (∃ (hpos : 0 < blockStartIdx I hI),
      let prev : Fin (llwSchedule I hI).runs.length :=
        ⟨blockStartIdx I hI - 1, by have := blockStartIdx_lt_length I hI; omega⟩
      ((llwSchedule I hI).runs[prev]).completed = false ∧
      ((llwSchedule I hI).runs[prev]).stop = blockStart I hI ∧
      ((llwSchedule I hI).runs[prev]).job ∈ criticalBlock I hI ∧
      ((llwSchedule I hI).runs[prev]).job ≠ blockFirst I hI) ∧
    (R - 1 < blockStart I hI ∧ blockStart I hI < llwThreshold) ∧
    (∀ S_opt : Schedule I, S_opt.weightedMakespan = opt I →
      ∃ j ∈ criticalBlock I hI, j ≠ blockFirst I hI ∧
        S_opt.finalStart j <
          (blockStart I hI + ((criticalBlock I hI).card : ℝ)) / R -
            ((criticalBlock I hI).card : ℝ)) ∧
    (((criticalBlock I hI).card : ℝ) * (R - 1) < blockStart I hI ∧
      2 ≤ (criticalBlock I hI).card ∧ (criticalBlock I hI).card ≤ 7) := by
  let S := llwSchedule I hI
  have hlenS : S.runs.length = (llwSchedule I hI).runs.length := rfl
  let bs : Fin S.runs.length := ⟨blockStartIdx I hI, blockStartIdx_lt_length I hI⟩
  let k := (criticalBlock I hI).card
  have hk_ge1 : 1 ≤ k := one_le_criticalBlock_card I hI
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
  -- Step 1: In every optimal schedule, some job `j* ∈ S` starts strictly before `(s₁ + k)/R - k`.
  have hopt_early : ∀ S_opt : Schedule I, S_opt.weightedMakespan = opt I →
      ∃ j ∈ criticalBlock I hI, j ≠ blockFirst I hI ∧
        S_opt.finalStart j < (blockStart I hI + (k : ℝ)) / R - (k : ℝ) := by
    intro S_opt hopt
    by_contra hall
    push Not at hall
    have hnot_good : ¬ IsGoodSetFor I hI S_opt := fun hg ↦ by
      have hle := llw_le_of_isGoodSetFor hI hg
      rw [hopt] at hle
      exact not_lt_of_ge hle hce
    apply hnot_good
    apply isGoodSetFor_of_lightest_and_start_ge hI hlight
    intro j hj
    by_cases hbf : j = blockFirst I hI
    · subst hbf
      have hrel1 := (property_one I hI).2.1
      have hstart1 : blockStart I hI ≤ S_opt.finalStart (blockFirst I hI) := by
        rw [← hrel1]; exact S_opt.release_le_finalStart _
      have hlt_s1 : (blockStart I hI + (k : ℝ)) / R - (k : ℝ) < blockStart I hI := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ R_pos]
        nlinarith [one_lt_R, blockStart_nonneg I hI]
      linarith
    · exact hall j hj hbf
  -- Step 2: Obtain one concrete optimal schedule and early job `j* ∈ S`.
  obtain ⟨S_opt, hopt⟩ := exists_opt_schedule I
  obtain ⟨jstar, hjstarS, hjstar_ne, hjstar_lt⟩ := hopt_early S_opt hopt
  have hs1_gt_k : (k : ℝ) * (R - 1) < blockStart I hI := by
    have h0 : 0 ≤ S_opt.finalStart jstar := S_opt.finalStart_nonneg jstar
    have hpos_rhs : 0 < (blockStart I hI + (k : ℝ)) / R - (k : ℝ) := lt_of_le_of_lt h0 hjstar_lt
    rw [sub_pos, lt_div_iff₀ R_pos] at hpos_rhs
    linarith
  have hs1_gt_R1 : R - 1 < blockStart I hI := by
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
    nlinarith [one_lt_R]
  have hjstar_rel_lt : (I.jobs jstar).release < blockStart I hI := by
    have h1 := S_opt.release_le_finalStart jstar
    have h2 : (blockStart I hI + (k : ℝ)) / R - (k : ℝ) < blockStart I hI := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ R_pos]
      nlinarith [one_lt_R, blockStart_nonneg I hI]
    linarith
  have hjstar_comp_gt : blockStart I hI < S.completionTime jstar := by
    have hb := criticalBlock_bounds hI hjstarS
    rw [S.completionTime_eq_unit hI]
    linarith
  -- Step 3: LLW cannot be idle right before `blockStart`, so `blockStartIdx > 0` and the
  -- preceding run `prev` stops at `blockStart` and is interrupted.
  have hpos : 0 < blockStartIdx I hI := by
    by_contra h0
    have hz : blockStartIdx I hI = 0 := by omega
    obtain ⟨r, hr, hrs, _⟩ := llw_no_idle hI (j := jstar) (t := (I.jobs jstar).release)
      le_rfl (lt_trans hjstar_rel_lt hjstar_comp_gt)
    obtain ⟨m, hm⟩ := List.mem_iff_getElem.mp hr
    have hle_start : blockStart I hI ≤ r.start := by
      rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hmpos
      · have hget : S.runs[bs] = r := by
          have : blockStartIdx I hI = m := by omega
          simpa [bs, Fin.getElem_fin, this] using hm.2
        change (S.runs[bs]).start ≤ r.start
        rw [hget]
      · let mf : Fin S.runs.length := ⟨m, hm.1⟩
        have hstep := S.stop_le_start_of_lt (a := bs) (b := mf)
          (by change blockStartIdx I hI < m; omega)
        have hlt_s := llw_run_start_lt_stop hI bs
        have hget : S.runs[mf] = r := hm.2
        rw [hget] at hstep
        change blockStart I hI < _ at hlt_s
        linarith
    linarith
  let prev : Fin S.runs.length :=
    ⟨blockStartIdx I hI - 1, by have := blockStartIdx_lt_length I hI; omega⟩
  have hprev_stop : (S.runs[prev]).stop = blockStart I hI := by
    have hle_s1 := S.stop_le_start_of_lt (a := prev) (b := bs)
      (by change blockStartIdx I hI - 1 < blockStartIdx I hI; omega)
    change (S.runs[prev]).stop ≤ blockStart I hI at hle_s1
    apply le_antisymm hle_s1
    by_contra hlt_gap
    push Not at hlt_gap
    let tmid := max (I.jobs jstar).release (S.runs[prev]).stop
    have htmid_lt : tmid < blockStart I hI := max_lt hjstar_rel_lt hlt_gap
    obtain ⟨r, hr, hrs, hre⟩ := llw_no_idle hI (j := jstar) (t := tmid)
      (le_max_left _ _) (lt_trans htmid_lt hjstar_comp_gt)
    obtain ⟨m, hm⟩ := List.mem_iff_getElem.mp hr
    let mf : Fin S.runs.length := ⟨m, hm.1⟩
    by_cases hmp : m ≤ prev.val
    · have hstop_le : r.stop ≤ (S.runs[prev]).stop := by
        rcases eq_or_lt_of_le hmp with rfl | hlt
        · have : r = S.runs[prev] := hm.2.symm; rw [this]
        · have hstep := S.stop_le_start_of_lt (a := mf) (b := prev) hlt
          have hget : S.runs[mf] = r := hm.2
          rw [hget] at hstep
          linarith [(S.runs[prev]).start_le_stop]
      have : (S.runs[prev]).stop ≤ tmid := le_max_right _ _
      linarith
    · have hge_b : blockStartIdx I hI ≤ m := by change ¬ m ≤ blockStartIdx I hI - 1 at hmp; omega
      have hstart_ge : blockStart I hI ≤ r.start := by
        rcases eq_or_lt_of_le hge_b with rfl | hlt
        · have : r = S.runs[bs] := hm.2.symm
          rw [this]; exact le_rfl
        · have hstep := S.stop_le_start_of_lt (a := bs) (b := mf) hlt
          have hget : S.runs[mf] = r := hm.2
          rw [hget] at hstep
          have hlt_s := llw_run_start_lt_stop hI bs
          change blockStart I hI < _ at hlt_s
          linarith
      linarith
  have hprev_nc : (S.runs[prev]).completed = false := by
    by_contra hnt
    have hcomp : (S.runs[prev]).completed = true := by
      cases h : (S.runs[prev]).completed <;> simp_all
    have hss := S.start_stop_eq_of_completed (k := prev) rfl hcomp
    exact no_completion_at_blockStart I hI (S.runs[prev]).job (hss.2.symm.trans hprev_stop)
  -- Step 4: Analyze `h = (S.runs[prev]).job` using `llw_interrupted_spec`.
  obtain ⟨hprev_lt_th, hprev_lt_stop, hprev_phase, hk1, _, hwt_lt, _, hprev_heav⟩ :=
    llw_interrupted_spec hI prev hprev_nc
  have hs1_lt_th : blockStart I hI < llwThreshold := by
    rw [← hprev_stop]
    exact lt_trans hprev_phase (lwPhaseEnd_lt_llwThreshold hprev_lt_th)
  let h := (S.runs[prev]).job
  have hnext_eq : S.runs[prev.val + 1]'hk1 = S.runs[bs] := by
    simp [prev, bs, Nat.sub_add_cancel hpos]
  have hnext_job : (S.runs[prev.val + 1]'hk1).job = blockFirst I hI := by
    rw [hnext_eq]
    unfold blockFirst blockJob blockRunIdx; simp [S, bs]
  have hwh_lt_first : (I.jobs h).weight < (I.jobs (blockFirst I hI)).weight := by
    simpa [S, h, hnext_job] using hwt_lt
  have hh_ne_first : h ≠ blockFirst I hI := fun heq ↦ by
    rw [heq] at hwh_lt_first; exact lt_irrefl _ hwh_lt_first
  have hwc_le_wh : (I.jobs (criticalJob I hI)).weight ≤ (I.jobs h).weight := by
    have hjstar_unc : (S.runs[prev]).start < S.completionTime jstar := by
      linarith
    have hle := hprev_heav jstar hjstar_unc (by rwa [hprev_stop])
    exact le_trans (hlight jstar hjstarS) hle
  -- Step 5: Show `h ∈ criticalBlock I hI`.
  have hh_start_ge : blockStart I hI ≤ S.finalStart h := by
    have hle_idx : prev ≤ S.completionIdx h := llw_run_le_completionIdx hI prev
    have hne_idx : prev ≠ S.completionIdx h := by
      intro heq
      have hcomp := (S.completionIdx_spec h).2
      have : S.runs[S.completionIdx h] = S.runs[prev] := by congr 1; exact heq.symm
      rw [this, hprev_nc] at hcomp
      exact Bool.noConfusion hcomp
    have hidx_gt : prev < S.completionIdx h := lt_of_le_of_ne hle_idx hne_idx
    have hge_idx : blockStartIdx I hI ≤ (S.completionIdx h).val := by
      change prev.val < (S.completionIdx h).val at hidx_gt
      change blockStartIdx I hI - 1 < (S.completionIdx h).val at hidx_gt
      omega
    rcases eq_or_lt_of_le hge_idx with heq | hlt
    · have hget : S.runs[S.completionIdx h] = S.runs[bs] := by
        congr 1; exact Fin.ext heq.symm
      rw [S.finalStart_eq_getElem h, hget]; exact le_rfl
    · have hstep := S.stop_le_start_of_lt (a := bs) (b := S.completionIdx h) hlt
      rw [← S.finalStart_eq_getElem h] at hstep
      have hlt_s := llw_run_start_lt_stop hI bs
      change blockStart I hI < _ at hlt_s
      linarith
  have hh_comp_le : S.completionTime h ≤ S.completionTime (criticalJob I hI) := by
    have hcrit := S.le_weightedMakespan h
    rw [← criticalJob_spec I hI] at hcrit
    have hwc_pos : 0 < (I.jobs (criticalJob I hI)).weight := (I.jobs (criticalJob I hI)).weight_pos
    have h1 : (I.jobs (criticalJob I hI)).weight * S.completionTime h ≤
        (I.jobs h).weight * S.completionTime h :=
      mul_le_mul_of_nonneg_right hwc_le_wh (S.completionTime_nonneg h)
    have h2 : (I.jobs (criticalJob I hI)).weight * S.completionTime h ≤
        (I.jobs (criticalJob I hI)).weight * S.completionTime (criticalJob I hI) :=
      le_trans h1 hcrit
    exact le_of_mul_le_mul_left h2 hwc_pos
  have hh_mem : h ∈ criticalBlock I hI := mem_criticalBlock_of_bounds hI hh_start_ge hh_comp_le
  have hk_ge2 : 2 ≤ k := by
    have hsub : ({h, blockFirst I hI} : Finset (Fin I.n)) ⊆ criticalBlock I hI := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hh_mem
      · rw [Finset.mem_singleton.mp hx']; exact blockFirst_mem I hI
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hh_ne_first] at hcard
    exact hcard
  have hk_le7 : k ≤ 7 := by
    have hR1 : 0 < R - 1 := by linarith [one_lt_R]
    have hlt8 : (k : ℝ) * (R - 1) < 8 * (R - 1) :=
      lt_trans (lt_trans hs1_gt_k hs1_lt_th) llwThreshold_lt_eight_mul
    have hk_lt8 : (k : ℝ) < 8 := lt_of_mul_lt_mul_right hlt8 hR1.le
    have hk_nat : k < 8 := by exact_mod_cast hk_lt8
    omega
  exact ⟨⟨hpos, hprev_nc, hprev_stop, hh_mem, hh_ne_first⟩,
    ⟨hs1_gt_R1, hs1_lt_th⟩, hopt_early, ⟨hs1_gt_k, hk_ge2, hk_le7⟩⟩

/-! ### Interruption-Chain Iteration and Pigeonhole Bound -/

/-- Along any contiguous block of interrupted runs `[idx₀, idx₁)` in `llwSchedule I hI`, the
start times advance by at most `lwPhaseEnd` per step, strictly increase, have strictly increasing
job weights, and each post-interruption run starts at its job's release time. -/
theorem interruption_chain_props {I : Instance} (hI : I.IsUnit) {idx₀ idx₁ : ℕ}
    (hidx₁ : idx₁ < (llwSchedule I hI).runs.length) (hle : idx₀ ≤ idx₁)
    (hinter : ∀ p (hp : p < (llwSchedule I hI).runs.length), idx₀ ≤ p → p < idx₁ →
      ((llwSchedule I hI).runs[p]'hp).completed = false) :
    (∀ d (hd : idx₀ + d ≤ idx₁),
      ((llwSchedule I hI).runs[idx₀ + d]'(by omega)).start ≤
        lwPhaseEnd^[d] ((llwSchedule I hI).runs[idx₀]'(by omega)).start) ∧
    (∀ a b (ha : idx₀ + a ≤ idx₁) (hb : idx₀ + b ≤ idx₁), a < b →
      ((llwSchedule I hI).runs[idx₀ + a]'(by omega)).start <
        ((llwSchedule I hI).runs[idx₀ + b]'(by omega)).start ∧
      (I.jobs ((llwSchedule I hI).runs[idx₀ + a]'(by omega)).job).weight <
        (I.jobs ((llwSchedule I hI).runs[idx₀ + b]'(by omega)).job).weight) ∧
    (∀ d, 1 ≤ d → ∀ (hd2 : idx₀ + d ≤ idx₁),
      (I.jobs ((llwSchedule I hI).runs[idx₀ + d]'(by omega)).job).release =
        ((llwSchedule I hI).runs[idx₀ + d]'(by omega)).start) := by
  let S := llwSchedule I hI
  have hlenS : S.runs.length = (llwSchedule I hI).runs.length := rfl
  have hstep : ∀ p (hp : idx₀ ≤ p) (hlt : p < idx₁),
      (S.runs[p]'(by omega)).start < (S.runs[p + 1]'(by omega)).start ∧
      (S.runs[p + 1]'(by omega)).start < lwPhaseEnd (S.runs[p]'(by omega)).start ∧
      (I.jobs (S.runs[p]'(by omega)).job).weight <
        (I.jobs (S.runs[p + 1]'(by omega)).job).weight ∧
      (I.jobs (S.runs[p + 1]'(by omega)).job).release = (S.runs[p + 1]'(by omega)).start := by
    intro p hp hlt
    have hnc := hinter p (by omega) hp hlt
    obtain ⟨_, hlt1, hlt2, hk1, hs', hw', hr', _⟩ :=
      llw_interrupted_spec hI ⟨p, by omega⟩ hnc
    refine ⟨hs'.symm ▸ hlt1, hs'.symm ▸ hlt2, hw', hr'.trans hs'.symm⟩
  have hiter : ∀ d (hd : idx₀ + d ≤ idx₁),
      (S.runs[idx₀ + d]'(by omega)).start ≤ lwPhaseEnd^[d] (S.runs[idx₀]'(by omega)).start := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hst := hstep (idx₀ + m) (by omega) (by omega)
      have hprev := ih (by omega)
      have hmono := lwPhaseEnd_strictMono.monotone hprev
      rw [Function.iterate_succ_apply']
      exact le_trans hst.2.1.le hmono
  have hmono : ∀ a b (ha : idx₀ + a ≤ idx₁) (hb : idx₀ + b ≤ idx₁), a < b →
      (S.runs[idx₀ + a]'(by omega)).start < (S.runs[idx₀ + b]'(by omega)).start ∧
      (I.jobs (S.runs[idx₀ + a]'(by omega)).job).weight <
        (I.jobs (S.runs[idx₀ + b]'(by omega)).job).weight := by
    intro a b ha hb hab
    induction b with
    | zero => omega
    | succ m ih =>
      have hst := hstep (idx₀ + m) (by omega) (by omega)
      by_cases ham : a = m
      · subst ham; exact ⟨hst.1, hst.2.2.1⟩
      · have hprev := ih (by omega) (by omega)
        exact ⟨lt_trans hprev.1 hst.1, lt_trans hprev.2 hst.2.2.1⟩
  have hrel : ∀ d (hd1 : 1 ≤ d) (hd2 : idx₀ + d ≤ idx₁),
      (I.jobs (S.runs[idx₀ + d]'(by omega)).job).release = (S.runs[idx₀ + d]'(by omega)).start := by
    intro d hd1 hd2
    have hst := hstep (idx₀ + (d - 1)) (by omega) (by omega)
    have hidx : idx₀ + (d - 1) + 1 = idx₀ + d := by omega
    simpa [hidx] using hst.2.2.2
  exact ⟨hiter, hmono, hrel⟩

/-- **Pigeonhole interruption-chain bound**: if `r ≥ k = |S|` consecutive runs immediately
preceding `blockStartIdx I hI` are interrupted (`k ≥ 2`) and the critical job is lightest in `S`,
then LLW achieves competitive ratio at most `R` on `I`. -/
theorem llw_le_R_opt_of_interruption_chain_ge_k {I : Instance} (hI : I.IsUnit)
    (hlight : CriticalIsLightest I hI) (hk2 : 2 ≤ (criticalBlock I hI).card)
    {idx₀ : ℕ} (hr : (criticalBlock I hI).card ≤ blockStartIdx I hI - idx₀)
    (hinter : ∀ p (hp : p < (llwSchedule I hI).runs.length), idx₀ ≤ p → p < blockStartIdx I hI →
      ((llwSchedule I hI).runs[p]'hp).completed = false) :
    (llwSchedule I hI).weightedMakespan ≤ R * opt I := by
  classical
  let S := llwSchedule I hI
  have hlenS : S.runs.length = (llwSchedule I hI).runs.length := rfl
  let idx₁ := blockStartIdx I hI
  have hidx₁_lt : idx₁ < S.runs.length := blockStartIdx_lt_length I hI
  let bs : Fin S.runs.length := ⟨idx₁, hidx₁_lt⟩
  let k := (criticalBlock I hI).card
  let r := idx₁ - idx₀
  have hle : idx₀ ≤ idx₁ := by omega
  obtain ⟨_, hmono, hrel⟩ := interruption_chain_props hI hidx₁_lt hle hinter
  -- Let `p = r - k`, so `p < r` and the `k` distinct jobs `a(p+1), ..., a(r)` all arrive at
  -- `t(d) ∈ [t(p+1), s₁]` and are strictly heavier than `a(p)`.
  let p := r - k
  have hp_lt : p < r := by omega
  let a : ∀ d, idx₀ + d ≤ idx₁ → Fin I.n := fun d hd ↦ (S.runs[idx₀ + d]'(by omega)).job
  let t : ∀ d, idx₀ + d ≤ idx₁ → ℝ := fun d hd ↦ (S.runs[idx₀ + d]'(by omega)).start
  let Afun : Fin k → Fin I.n := fun i ↦ a (p + 1 + i.val) (by omega)
  have hA_inj : Function.Injective Afun := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hw := (hmono (p + 1 + i.val) (p + 1 + j.val) (by omega) (by omega) (by omega)).2
      change (I.jobs (Afun i)).weight < (I.jobs (Afun j)).weight at hw
      rw [hij] at hw
      exact lt_irrefl _ hw
    · have hw := (hmono (p + 1 + j.val) (p + 1 + i.val) (by omega) (by omega) (by omega)).2
      change (I.jobs (Afun j)).weight < (I.jobs (Afun i)).weight at hw
      rw [hij] at hw
      exact lt_irrefl _ hw
  let A : Finset (Fin I.n) := Finset.univ.image Afun
  have hA_card : A.card = k := by
    rw [Finset.card_image_of_injective _ hA_inj, Finset.card_univ, Fintype.card_fin]
  -- Every job `y ∈ A` has `w(a(p)) < w_y`, `r_y ≤ blockStart`, and `blockStart ≤ S.finalStart y`.
  have hA_props : ∀ y ∈ A,
      (I.jobs (a p (by omega))).weight < (I.jobs y).weight ∧
      (I.jobs y).release ≤ blockStart I hI ∧
      blockStart I hI ≤ S.finalStart y := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    let d := p + 1 + i.val
    have hd_le : idx₀ + d ≤ idx₁ := by omega
    have hw : (I.jobs (a p (by omega))).weight < (I.jobs (Afun i)).weight :=
      (hmono p d (by omega) hd_le (by omega)).2
    have hrel_y : (I.jobs (Afun i)).release = t d hd_le := hrel d (by omega) hd_le
    have hrel_le : (I.jobs (Afun i)).release ≤ blockStart I hI := by
      rw [hrel_y]
      rcases eq_or_lt_of_le (by omega : d ≤ r) with heq | hlt
      · have hidx_eq : idx₀ + d = idx₁ := by omega
        have hstart_eq : (S.runs[idx₀ + d]'(by omega)).start = blockStart I hI := by
          simp [S, blockStart, idx₁, hidx_eq]
        exact le_of_eq hstart_eq
      · have hst := (hmono d r hd_le (by omega) hlt).1
        have hidx_eq : idx₀ + r = idx₁ := by omega
        have hr_eq : (S.runs[idx₀ + r]'(by omega)).start = blockStart I hI := by
          simp [S, blockStart, idx₁, hidx_eq]
        linarith
    have hstart_ge : blockStart I hI ≤ S.finalStart (Afun i) := by
      have hci_ge : idx₀ + d ≤ (S.completionIdx (Afun i)).val :=
        llw_run_le_completionIdx hI ⟨idx₀ + d, by omega⟩
      have hci_ge1 : idx₁ ≤ (S.completionIdx (Afun i)).val := by
        by_contra hlt_idx
        push Not at hlt_idx
        have hnc := hinter (S.completionIdx (Afun i)).val (S.completionIdx (Afun i)).isLt
          (by omega) hlt_idx
        have hc := (S.completionIdx_spec (Afun i)).2
        rw [Fin.getElem_fin] at hc
        rw [hnc] at hc
        exact Bool.noConfusion hc
      rcases eq_or_lt_of_le hci_ge1 with heq | hlt
      · have hget : S.runs[S.completionIdx (Afun i)] = S.runs[bs] := by
          congr 1; exact Fin.ext heq.symm
        rw [S.finalStart_eq_getElem (Afun i), hget]; exact le_rfl
      · have hstep := S.stop_le_start_of_lt (a := bs) (b := S.completionIdx (Afun i)) hlt
        rw [← S.finalStart_eq_getElem (Afun i)] at hstep
        have hlt_s := llw_run_start_lt_stop hI bs
        change blockStart I hI < _ at hlt_s
        linarith
    exact ⟨hw, hrel_le, hstart_ge⟩
  -- Key pigeonhole step: every job in `criticalBlock I hI` arrives at or after `t(p + 1)`.
  have htp1_le_rel : ∀ x ∈ criticalBlock I hI, t (p + 1) (by omega) ≤ (I.jobs x).release := by
    intro x hxS
    by_contra hlt_rel
    push Not at hlt_rel
    -- Interrupted run `idx₀ + p` has stop `t(p + 1)` and job `a(p)`.
    have hnc_p := hinter (idx₀ + p) (by omega) (by omega) (by omega)
    let ip : Fin S.runs.length := ⟨idx₀ + p, by omega⟩
    obtain ⟨_, _, _, hk1, hs', _, _, hprev_heav⟩ := llw_interrupted_spec hI ip hnc_p
    have hstop_eq : (S.runs[ip]).stop = t (p + 1) (by omega) := by
      have hidx_eq : idx₀ + p + 1 = idx₀ + (p + 1) := by omega
      rw [← hs']
      change (S.runs[idx₀ + p + 1]'hk1).start = (S.runs[idx₀ + (p + 1)]'(by omega)).start
      simp [hidx_eq]
    have hx_unc : (S.runs[ip]).start < S.completionTime x := by
      have hb := criticalBlock_bounds hI hxS
      have hce := S.completionTime_eq_unit hI x
      have hst_lt : (S.runs[ip]).start < blockStart I hI := by
        have hst := (hmono p r (by omega) (by omega) hp_lt).1
        change (S.runs[ip]).start < (S.runs[idx₀ + r]'(by omega)).start at hst
        have hidx_eq : idx₀ + r = idx₁ := by omega
        have hr_eq : (S.runs[idx₀ + r]'(by omega)).start = blockStart I hI := by
          simp [S, blockStart, idx₁, hidx_eq]
        linarith
      linarith
    have hwx_le : (I.jobs x).weight ≤ (I.jobs (a p (by omega))).weight :=
      hprev_heav x hx_unc (hstop_eq.symm ▸ hlt_rel)
    -- Every `y ∈ A` must belong to `(criticalBlock I hI).erase x`, contradicting `|A| = k`.
    have hA_sub : A ⊆ (criticalBlock I hI).erase x := by
      intro y hyA
      obtain ⟨hy_wt, hy_rel, hy_start⟩ := hA_props y hyA
      have hb_x := criticalBlock_bounds hI hxS
      have hy_comp_le_sx : S.completionTime y ≤ S.finalStart x := by
        by_contra hgt
        push Not at hgt
        have hheav := llw_heaviest_at_start hI (S.completionIdx x) (i := y)
          (by rw [← S.finalStart_eq_getElem x]; exact le_trans hy_rel hb_x.1)
          (by rw [← S.finalStart_eq_getElem x]; exact hgt)
        rw [(S.completionIdx_spec x).1] at hheav
        linarith
      have hce_x := S.completionTime_eq_unit hI x
      have hy_ne_x : y ≠ x := by
        intro hxy; rw [hxy] at hy_comp_le_sx; linarith
      have hy_mem_S : y ∈ criticalBlock I hI :=
        mem_criticalBlock_of_bounds hI hy_start (by linarith)
      exact Finset.mem_erase.mpr ⟨hy_ne_x, hy_mem_S⟩
    have hcard_le := Finset.card_le_card hA_sub
    rw [hA_card, Finset.card_erase_of_mem hxS] at hcard_le
    omega
  -- Chain iteration from `idx₀ + (p + 1)` to `idx₁` (`k - 1` steps).
  have hsub_chain : ∀ q (hq : q < S.runs.length), idx₀ + (p + 1) ≤ q → q < idx₁ →
      (S.runs[q]'hq).completed = false :=
    fun q hq h1 h2 ↦ hinter q hq (by omega) h2
  have hiter_sub := (interruption_chain_props hI hidx₁_lt (by omega : idx₀ + (p + 1) ≤ idx₁)
    hsub_chain).1 (k - 1) (by omega)
  have hidx_end : idx₀ + (p + 1) + (k - 1) = idx₁ := by omega
  have hs1_le : blockStart I hI ≤ lwPhaseEnd^[k - 1] (t (p + 1) (by omega)) := by
    have h1 : ((llwSchedule I hI).runs[idx₀ + (p + 1) + (k - 1)]'(by omega)).start =
        blockStart I hI := by
      simp [blockStart, idx₁, hidx_end]
    rwa [h1] at hiter_sub
  -- Combine `opt ≥ w_c · (t(p + 1) + k)` with the unified bound `lwPhaseEnd_iterate_add_le`.
  have htp1_nonneg : 0 ≤ t (p + 1) (by omega) := (S.runs[idx₀ + (p + 1)]'(by omega)).start_nonneg
  have hwc_pos : 0 < (I.jobs (criticalJob I hI)).weight := (I.jobs (criticalJob I hI)).weight_pos
  have hopt_ge := mul_add_card_le_opt hI (criticalBlock_nonempty I hI)
    (w₀ := (I.jobs (criticalJob I hI)).weight) (t₀ := t (p + 1) (by omega))
    hwc_pos.le hlight htp1_le_rel
  have hmaster := lwPhaseEnd_iterate_add_le hk2 htp1_nonneg
  rw [llw_weightedMakespan_eq_block]
  have h1 : blockStart I hI + (k : ℝ) ≤ R * (t (p + 1) (by omega) + (k : ℝ)) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hwc_pos.le
  have h3 := mul_le_mul_of_nonneg_left hopt_ge R_pos.le
  linarith

end Papers.arxiv_2510_09589
