module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Basu, "Competing Bandits in Matching
   Markets via Super Stability", arXiv:2506.15926 (v2), https://arxiv.org/abs/2506.15926.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15926.Centralized

import Mathlib.Tactic

/-!
# Decentralized Two-Sided Matching Bandit (`arxiv-2506.15926v2`, §4 and Appendix A)

Formalizes the decentralized matching bandit protocol of Section 4 (`decentralized.tex:1–26`)
and Algorithms 3 and 4 (`\label{alg:decentralizedArm}`, `\label{alg:decentralizedUser}`,
`appendix_algo.tex:45–125`) from Soumya Basu, *"Competing Bandits in Matching Markets via
Super Stability"* (`arXiv:2506.15926v2`) under standard Lean axioms:
- `phaseStart`, `phaseIndex`, `adaptivePhaseStart`, `adaptivePhaseIndex`: phase schedule
  utilities for fixed and sample-path-adaptive phase durations.
- `Alg34State`, `alg34Init`, `alg34RoundStep`, `alg34Loop`, `alg34PhaseRunBool`, `alg34PhaseRun`,
  `alg34PhaseLen`, `alg34PhaseSuccess`, `alg34PhaseMatch?`: round-by-round local agent state
  and phase-control protocol with explicit `N^2 + 1` cap and persistent historical proposers.
- `Alg34Bisim`, `alg34RoundStep_bisim`, `alg34PhaseLen_eq_min_extendedGSSteps`,
  `alg34PhaseMatch?_eq_extendedGS_of_success`, `alg34_nonempty_superStable_phase_outcome`: exact
  bisimulation between Algorithms 3–4 and Algorithm 2 (`ExtendedGS.lean`).
- `decPhaseStartOf`, `decPhaseLenOf`, `decPhaseSuccess`, `decPhaseExplore`, `decExploreCount`,
  `IsDecentralizedExec`, `decentralizedExec`, `isDecentralizedExec_decentralizedExec`,
  `pullCount_ge_div_of_isDecentralizedExec`: full adaptive-phase decentralized execution.
-/

public section

open scoped BigOperators
open Relation GameTheory

namespace Papers.arxiv_2506_15926

section PhaseScheduleUtilities

/-- Starting round `t_s` of phase `s` for a phase-length sequence `len : ℕ → ℕ`. -/
def phaseStart (len : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => phaseStart len s + len s

@[simp] theorem phaseStart_zero (len : ℕ → ℕ) : phaseStart len 0 = 0 := by rfl

@[simp] theorem phaseStart_succ (len : ℕ → ℕ) (s : ℕ) :
    phaseStart len (s + 1) = phaseStart len s + len s := by rfl

theorem phaseStart_mono {len : ℕ → ℕ} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    phaseStart len s₁ ≤ phaseStart len s₂ := by
  induction hs with
  | refl => exact le_rfl
  | @step _ _ ih => exact ih.trans (Nat.le_add_right _ _)

theorem phaseStart_strictMono {len : ℕ → ℕ} (hlen : ∀ s, 1 ≤ len s) {s₁ s₂ : ℕ} (hs : s₁ < s₂) :
    phaseStart len s₁ < phaseStart len s₂ := by
  induction hs with
  | refl => exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (hlen s₁)) (by rw [phaseStart_succ])
  | @step _ _ ih => exact ih.trans_le (by rw [phaseStart_succ]; exact Nat.le_add_right _ _)

theorem le_phaseStart {len : ℕ → ℕ} (hlen : ∀ s, 1 ≤ len s) (s : ℕ) : s ≤ phaseStart len s := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Nat.lt_add_of_pos_right (hlen s)))

/-- Phase index `s` containing round `r` under phase lengths `len`. -/
def phaseIndex (len : ℕ → ℕ) (r : ℕ) : ℕ :=
  ∑ s ∈ Finset.range r, if phaseStart len (s + 1) ≤ r then 1 else 0

@[simp] theorem phaseIndex_zero (len : ℕ → ℕ) : phaseIndex len 0 = 0 := by
  rw [phaseIndex, Finset.sum_range_zero]

private theorem exists_phase_bounds {len : ℕ → ℕ} (hlen : ∀ s, 1 ≤ len s) (r : ℕ) :
    ∃ s ≤ r, phaseStart len s ≤ r ∧ r < phaseStart len (s + 1) := by
  induction r with
  | zero => exact ⟨0, le_rfl, le_rfl, by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one (hlen 0)⟩
  | @succ r ih =>
    obtain ⟨s, _, hlo, hhi⟩ := ih
    by_cases hlt : r + 1 < phaseStart len (s + 1)
    · exact ⟨s, by omega, by omega, hlt⟩
    · have heq : r + 1 = phaseStart len (s + 1) := by omega
      exact ⟨s + 1, by omega, heq.symm.le,
        by rw [heq, phaseStart_succ]; exact Nat.lt_add_of_pos_right (hlen (s + 1))⟩

theorem phaseIndex_eq_of_bounds {len : ℕ → ℕ} (hlen : ∀ s, 1 ≤ len s) {r s : ℕ}
    (hlo : phaseStart len s ≤ r) (hhi : r < phaseStart len (s + 1)) : phaseIndex len r = s := by
  have hs_le : s ≤ r := (le_phaseStart hlen s).trans hlo
  have hsum : ∑ k ∈ Finset.range r, (if phaseStart len (k + 1) ≤ r then 1 else 0) =
      (Finset.range s).card := by
    rw [← Finset.card_filter]; congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨_, hk⟩ ↦ ?_,
      fun hks ↦ ⟨lt_of_lt_of_le hks hs_le, (phaseStart_mono hks).trans hlo⟩⟩
    by_contra hns
    exact absurd ((phaseStart_mono (by omega : s + 1 ≤ k + 1)).trans hk) (not_le.mpr hhi)
  rw [phaseIndex, hsum, Finset.card_range]

theorem phaseStart_phaseIndex_le {len : ℕ → ℕ} (hlen : ∀ s, 1 ≤ len s) (r : ℕ) :
    phaseStart len (phaseIndex len r) ≤ r := by
  obtain ⟨_, _, hlo, hhi⟩ := exists_phase_bounds hlen r; rwa [phaseIndex_eq_of_bounds hlen hlo hhi]

theorem lt_phaseStart_phaseIndex_succ {len : ℕ → ℕ} (hlen : ∀ s, 1 ≤ len s) (r : ℕ) :
    r < phaseStart len (phaseIndex len r + 1) := by
  obtain ⟨_, _, hlo, hhi⟩ := exists_phase_bounds hlen r; rwa [phaseIndex_eq_of_bounds hlen hlo hhi]

theorem phaseIndex_phaseStart {len : ℕ → ℕ} (hlen : ∀ s, 1 ≤ len s) (s : ℕ) :
    phaseIndex len (phaseStart len s) = s :=
  phaseIndex_eq_of_bounds hlen le_rfl (phaseStart_strictMono hlen (Nat.lt_succ_self s))

theorem phaseIndex_mono {len : ℕ → ℕ} (hlen : ∀ s, 1 ≤ len s) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    phaseIndex len r₁ ≤ phaseIndex len r₂ := by
  by_contra hlt; push Not at hlt
  have h1 := phaseStart_phaseIndex_le hlen r₁; have h2 := lt_phaseStart_phaseIndex_succ hlen r₂
  have h3 := phaseStart_mono (show phaseIndex len r₂ + 1 ≤ phaseIndex len r₁ by omega) (len := len)
  omega

theorem phaseStart_pred_lt {len : ℕ → ℕ} (hlen : ∀ s, 1 ≤ len s) {r s' : ℕ}
    (hs : phaseIndex len r = s' + 1) : phaseStart len s' < r :=
  lt_of_lt_of_le (phaseStart_strictMono hlen (Nat.lt_succ_self s'))
    (by have h := phaseStart_phaseIndex_le hlen r; rw [hs] at h; exact h)

/-- Starting round `t_s(ω)` of phase `s` for an adaptive schedule `len : ℕ → Ω → ℕ`. -/
def adaptivePhaseStart {Ω : Type*} (len : ℕ → Ω → ℕ) (s : ℕ) (ω : Ω) : ℕ :=
  phaseStart (fun k ↦ len k ω) s

@[simp] theorem adaptivePhaseStart_zero {Ω : Type*} (len : ℕ → Ω → ℕ) (ω : Ω) :
    adaptivePhaseStart len 0 ω = 0 := by rw [adaptivePhaseStart, phaseStart_zero]

@[simp] theorem adaptivePhaseStart_succ {Ω : Type*} (len : ℕ → Ω → ℕ) (s : ℕ) (ω : Ω) :
    adaptivePhaseStart len (s + 1) ω = adaptivePhaseStart len s ω + len s ω := by
  rw [adaptivePhaseStart, phaseStart_succ]; rfl

theorem adaptivePhaseStart_strictMono {Ω : Type*} {len : ℕ → Ω → ℕ} (hlen : ∀ s ω, 1 ≤ len s ω)
    {s₁ s₂ : ℕ} (hs : s₁ < s₂) (ω : Ω) :
    adaptivePhaseStart len s₁ ω < adaptivePhaseStart len s₂ ω :=
  phaseStart_strictMono (fun s ↦ hlen s ω) hs

/-- Adaptive phase index `s(r, ω)` containing round `r` under `len : ℕ → Ω → ℕ`. -/
def adaptivePhaseIndex {Ω : Type*} (len : ℕ → Ω → ℕ) (r : ℕ) (ω : Ω) : ℕ :=
  phaseIndex (fun k ↦ len k ω) r

@[simp] theorem adaptivePhaseIndex_zero {Ω : Type*} (len : ℕ → Ω → ℕ) (ω : Ω) :
    adaptivePhaseIndex len 0 ω = 0 := by rw [adaptivePhaseIndex, phaseIndex_zero]

theorem adaptivePhaseIndex_eq_of_bounds {Ω : Type*} {len : ℕ → Ω → ℕ} (hlen : ∀ s ω, 1 ≤ len s ω)
    {r s : ℕ} {ω : Ω} (hlo : adaptivePhaseStart len s ω ≤ r)
    (hhi : r < adaptivePhaseStart len (s + 1) ω) : adaptivePhaseIndex len r ω = s :=
  phaseIndex_eq_of_bounds (fun k ↦ hlen k ω) hlo hhi

theorem adaptivePhaseStart_adaptivePhaseIndex_le {Ω : Type*} {len : ℕ → Ω → ℕ}
    (hlen : ∀ s ω, 1 ≤ len s ω) (r : ℕ) (ω : Ω) :
    adaptivePhaseStart len (adaptivePhaseIndex len r ω) ω ≤ r :=
  phaseStart_phaseIndex_le (fun k ↦ hlen k ω) r

theorem lt_adaptivePhaseStart_adaptivePhaseIndex_succ {Ω : Type*} {len : ℕ → Ω → ℕ}
    (hlen : ∀ s ω, 1 ≤ len s ω) (r : ℕ) (ω : Ω) :
    r < adaptivePhaseStart len (adaptivePhaseIndex len r ω + 1) ω :=
  lt_phaseStart_phaseIndex_succ (fun k ↦ hlen k ω) r

theorem adaptivePhaseStart_pred_lt {Ω : Type*} {len : ℕ → Ω → ℕ} (hlen : ∀ s ω, 1 ≤ len s ω)
    {r s' : ℕ} {ω : Ω} (hs : adaptivePhaseIndex len r ω = s' + 1) :
    adaptivePhaseStart len s' ω < r := phaseStart_pred_lt (fun k ↦ hlen k ω) hs

end PhaseScheduleUtilities

section Algorithms34AndBisimulation

/-- Local agent and global flag state for a single phase of decentralized Algorithms 3 and 4
(`appendix_algo.tex:45–125`). -/
@[ext]
structure Alg34State (N K : ℕ) where
  /-- `uActive i j = true` iff arm `j` remains in user `i`'s active list `PR_{u,i}`. -/
  uActive : Fin N → Fin K → Bool
  /-- `aActive j i = true` iff user `i` remains in arm `j`'s active list `PR_{a,j}`. -/
  aActive : Fin K → Fin N → Bool
  /-- `aHist j i = true` iff user `i` belongs to arm `j`'s proposal history `H_j`. -/
  aHist : Fin K → Fin N → Bool
  /-- `uProposed i j = true` iff user `i` has proposed to arm `j` during this phase. -/
  uProposed : Fin N → Fin K → Bool
  /-- `uAcc i j = true` iff arm `j` currently accepts user `i`'s proposal. -/
  uAcc : Fin N → Fin K → Bool
  /-- Number of communication iterations elapsed in the current phase (`Alg 4 lines 92, 114`). -/
  iter : ℕ
  /-- Global `restart` flag at the end of the round (`appendix_algo.tex:75, 115, 124`). -/
  restart : Bool
  /-- Global `success` flag at the end of the round (`appendix_algo.tex:53, 93, 124`). -/
  success : Bool

/-- Initial phase state of Algorithms 3 and 4 (`appendix_algo.tex:53, 92`). -/
def alg34Init (N K : ℕ) : Alg34State N K where
  uActive := fun _ _ ↦ true
  aActive := fun _ _ ↦ true
  aHist := fun _ _ ↦ false
  uProposed := fun _ _ ↦ false
  uAcc := fun _ _ ↦ false
  iter := 0
  restart := false
  success := false

@[simp] theorem alg34Init_uActive (N K : ℕ) (i : Fin N) (j : Fin K) :
    (alg34Init N K).uActive i j = true := by unfold alg34Init; rfl
@[simp] theorem alg34Init_aActive (N K : ℕ) (j : Fin K) (i : Fin N) :
    (alg34Init N K).aActive j i = true := by unfold alg34Init; rfl
@[simp] theorem alg34Init_aHist (N K : ℕ) (j : Fin K) (i : Fin N) :
    (alg34Init N K).aHist j i = false := by unfold alg34Init; rfl
@[simp] theorem alg34Init_uProposed (N K : ℕ) (i : Fin N) (j : Fin K) :
    (alg34Init N K).uProposed i j = false := by unfold alg34Init; rfl
@[simp] theorem alg34Init_uAcc (N K : ℕ) (i : Fin N) (j : Fin K) :
    (alg34Init N K).uAcc i j = false := by unfold alg34Init; rfl
@[simp] theorem alg34Init_iter (N K : ℕ) : (alg34Init N K).iter = 0 := by unfold alg34Init; rfl
@[simp] theorem alg34Init_restart (N K : ℕ) : (alg34Init N K).restart = false := by
  unfold alg34Init; rfl
@[simp] theorem alg34Init_success (N K : ℕ) : (alg34Init N K).success = false := by
  unfold alg34Init; rfl

private def alg34Control {N K : ℕ} (anyEmpty anyDeleted : Bool) (iter' : ℕ)
    (uProposed' uAcc' : Fin N → Fin K → Bool) : Bool × Bool :=
  let userSing : Bool := (List.finRange N).all fun i ↦
    ((List.finRange K).filter fun j ↦ uAcc' i j).length == 1
  let armCovered : Bool := (List.finRange K).all fun j ↦
    !((List.finRange N).any fun i ↦ uProposed' i j) || (List.finRange N).any fun i ↦ uAcc' i j
  if anyEmpty then (true, false)
  else if anyDeleted then
    if iter' == N ^ 2 + 1 then (true, false) else (false, false)
  else (true, userSing && armCovered)

/-- Single round of Algorithms 3 & 4 (`appendix_algo.tex:56–65, 98–119`) together with the ordered
two-flag phase-control reductions (`appendix_algo.tex:124`) capped at `H = N^2 + 1`. -/
def alg34RoundStep {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (aPref : Fin K → Fin N → Fin N → Bool) (st : Alg34State N K) : Alg34State N K :=
  let props := alg2Proposes uPref st.uActive
  let aHist' : Fin K → Fin N → Bool := fun j i ↦ st.aHist j i || props i j
  let srcA := alg2SourcesA aPref aHist'
  let uniqSrc : Fin K → Bool := fun j ↦ ((List.finRange N).filter (srcA j)).length == 1
  let aActive' : Fin K → Fin N → Bool := fun j i ↦
    st.aActive j i &&
      ((List.finRange N).all fun s ↦ !(srcA j s && aPref j s i)) &&
      (uniqSrc j || !srcA j i)
  let deletedPair : Fin N → Fin K → Bool := fun i j ↦ st.aActive j i && !(aActive' j i)
  let uActive' : Fin N → Fin K → Bool := fun i j ↦ st.uActive i j && !(deletedPair i j)
  let uProposed' : Fin N → Fin K → Bool := fun i j ↦ st.uProposed i j || props i j
  let uAcc' : Fin N → Fin K → Bool := fun i j ↦ srcA j i && uniqSrc j
  let anyDeleted : Bool :=
    (List.finRange N).any fun i ↦ (List.finRange K).any fun j ↦ deletedPair i j
  let anyEmpty : Bool := alg2HasEmptyUser uActive'
  let ctrl := alg34Control anyEmpty anyDeleted (st.iter + 1) uProposed' uAcc'
  { uActive := uActive', aActive := aActive', aHist := aHist', uProposed := uProposed',
    uAcc := uAcc', iter := st.iter + 1, restart := ctrl.1, success := ctrl.2 }

/-- Fuel-bounded execution of `alg34RoundStep` until `restart = true`. -/
def alg34Loop {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (aPref : Fin K → Fin N → Fin N → Bool) : ℕ → Alg34State N K → Alg34State N K
  | 0, st => st
  | n + 1, st =>
    let st' := alg34RoundStep uPref aPref st
    if st'.restart then st' else alg34Loop uPref aPref n st'

/-- Computable phase simulation of Algorithms 3 & 4 from Boolean adjacency matrices `(PuB, PaB)`.
-/
def alg34PhaseRunBool {N K : ℕ} (PuB : Fin N → Fin K → Fin K → Bool)
    (PaB : Fin K → Fin N → Fin N → Bool) : Alg34State N K :=
  alg34Loop (userStrictPrefB PuB) (armStrictPrefB PaB) (N ^ 2 + 1) (alg34Init N K)

/-- Phase-end state of Algorithms 3 & 4 on frozen partial preference digraphs `(Pu, Pa)`. -/
noncomputable def alg34PhaseRun {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) : Alg34State N K := by
  classical
  exact alg34PhaseRunBool (fun i j j' ↦ decide ((Pu i).Adj j j'))
    (fun j i i' ↦ decide ((Pa j).Adj i i'))

private theorem alg34PhaseRun_eq_bool {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) [∀ i, DecidableRel (Pu i).Adj]
    [∀ j, DecidableRel (Pa j).Adj] :
    alg34PhaseRun Pu Pa = alg34PhaseRunBool (fun i j j' ↦ decide ((Pu i).Adj j j'))
      (fun j i i' ↦ decide ((Pa j).Adj i i')) := by
  classical
  unfold alg34PhaseRun; congr 1 <;> (funext _ _ _; exact decide_eq_decide.mpr .rfl)

/-- Duration (number of rounds `1 ≤ len ≤ N^2 + 1`) of a phase of Algorithms 3 & 4 on `(Pu, Pa)`.
-/
noncomputable def alg34PhaseLen {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) : ℕ := (alg34PhaseRun Pu Pa).iter

/-- Global `success` flag at the end of a phase of Algorithms 3 & 4 on `(Pu, Pa)`. -/
noncomputable def alg34PhaseSuccess {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) : Bool := (alg34PhaseRun Pu Pa).success

private def mkPEquiv {N K : ℕ} (f : Fin N → Option (Fin K))
    (hinj : ∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂) : Fin N ≃. Fin K where
  toFun := f
  invFun j := (List.finRange N).find? fun i ↦ f i == some j
  inv i j := ⟨fun h ↦ by simpa using List.find?_some h, fun h ↦ by
    cases hres : (List.finRange N).find? fun i' ↦ f i' == some j with
    | none => exact absurd h (by simpa using List.find?_eq_none.mp hres i (List.mem_finRange i))
    | some i' => exact congrArg some (hinj i' i j (by simpa using List.find?_some hres) h)⟩

private def alg34StateMatch? {N K : ℕ} (st : Alg34State N K) : Option (Fin N ≃. Fin K) :=
  if st.success then
    let f : Fin N → Option (Fin K) := fun i ↦ (List.finRange K).find? fun j ↦ st.uAcc i j
    if hinj : ∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂ then
      some (mkPEquiv f hinj)
    else none
  else none

/-- Certified partner matching saved at the end of a successful phase of Algorithms 3 & 4
(`appendix_algo.tex:53, 95`). -/
noncomputable def alg34PhaseMatch? {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) : Option (Fin N ≃. Fin K) :=
  alg34StateMatch? (alg34PhaseRun Pu Pa)

/-- Exact state correspondence invariant between Algorithms 3 & 4 (`Alg34State`) and Algorithm 2
(`Alg2State`). -/
def Alg34Bisim {N K : ℕ} (st34 : Alg34State N K) (st2 : Alg2State N K) : Prop :=
  (∀ i j, st34.uActive i j = st2.active i j) ∧
  (∀ j i, st34.aActive j i = st2.active i j) ∧
  (∀ j i, st34.aHist j i = st2.hist j i) ∧
  (∀ i j, st34.uProposed i j = st2.hist j i) ∧
  (∀ i j, st34.uAcc i j = st2.prop i j)

theorem alg34Init_bisim (N K : ℕ) : Alg34Bisim (alg34Init N K) (alg2Init N K) :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private theorem filter_finRange_length_eq_one_iff {m : ℕ} {p : Fin m → Bool} :
    ((List.finRange m).filter p).length = 1 ↔ ∃! x : Fin m, p x = true := by
  have hnodup : ((List.finRange m).filter p).Nodup := (List.nodup_finRange m).filter p
  have hto : ((List.finRange m).filter p).toFinset = Finset.univ.filter fun x ↦ p x = true := by
    ext x; simp
  rw [← List.toFinset_card_of_nodup hnodup, hto, Finset.card_eq_one]; constructor
  · rintro ⟨x, hx⟩; refine ⟨x, ?_, fun y hy ↦ ?_⟩
    · have : x ∈ Finset.univ.filter (fun z ↦ p z = true) := hx ▸ Finset.mem_singleton_self x
      exact (Finset.mem_filter.mp this).2
    · have : y ∈ ({x} : Finset (Fin m)) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
      exact Finset.mem_singleton.mp this
  · rintro ⟨x, hx, huniq⟩; refine ⟨x, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    · intro y hy; exact huniq y (Finset.mem_filter.mp hy).2

private theorem find?_finRange_eq_some_iff_of_unique {m : ℕ} {p : Fin m → Bool}
    (huniq : ∃! x : Fin m, p x = true) {x : Fin m} :
    (List.finRange m).find? p = some x ↔ p x = true := by
  obtain ⟨x₀, hx₀, hux₀⟩ := huniq
  cases hres : (List.finRange m).find? p with
  | none =>
    exact absurd hx₀ (by simpa using List.find?_eq_none.mp hres x₀ (List.mem_finRange x₀))
  | some y =>
    have hy : p y = true := List.find?_some hres
    constructor
    · intro h; obtain rfl := Option.some.inj h; exact hy
    · intro hx; exact congrArg some ((hux₀ y hy).trans (hux₀ x hx).symm)

/-- **One-step bisimulation** between `alg34RoundStep` and `alg2Step`: preserves `uActive`,
`aActive`, `aHist`, `uProposed`, `uAcc`, and agrees on `anyDeleted`, `anyEmpty`, and
uniqueness of arm acceptances. -/
theorem alg34RoundStep_bisim {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (aPref : Fin K → Fin N → Fin N → Bool) {st34 : Alg34State N K} {st2 : Alg2State N K}
    (h : Alg34Bisim st34 st2) :
    let st34' := alg34RoundStep uPref aPref st34
    let res2 := alg2Step uPref aPref st2
    Alg34Bisim st34' res2.1 ∧
      ((List.finRange N).any fun i ↦
        (List.finRange K).any fun j ↦ st34.aActive j i && !(st34'.aActive j i)) = res2.2 ∧
      alg2HasEmptyUser st34'.uActive = alg2HasEmptyUser res2.1.active ∧
      st34'.iter = st34.iter + 1 ∧
      (∀ i₁ i₂ j, st34'.uAcc i₁ j = true → st34'.uAcc i₂ j = true → i₁ = i₂) := by
  obtain ⟨huA, haA, haH, huP, _⟩ := h
  have huA_eq : st34.uActive = st2.active := funext fun i ↦ funext fun j ↦ huA i j
  have haH_eq : (fun j i ↦ st34.aHist j i || alg2Proposes uPref st34.uActive i j) =
      (alg2Step uPref aPref st2).1.hist := by
    funext j i; rw [alg2Step_fst_hist, haH j i, huA_eq]
  have haH_pt : ∀ j i, (st34.aHist j i || alg2Proposes uPref st34.uActive i j) =
      (alg2Step uPref aPref st2).1.hist j i := fun j i ↦ congrFun (congrFun haH_eq j) i
  have haA' : ∀ j i, (alg34RoundStep uPref aPref st34).aActive j i =
      (alg2Step uPref aPref st2).1.active i j := fun j i ↦ by
    rw [alg2Step_fst_active]; dsimp only [alg34RoundStep]; rw [haA j i, haH_eq]
  have huA' : ∀ i j, (alg34RoundStep uPref aPref st34).uActive i j =
      (alg2Step uPref aPref st2).1.active i j := fun i j ↦ by
    rw [← haA' j i]; dsimp only [alg34RoundStep]; rw [huA i j, ← haA j i]
    cases st34.aActive j i <;> simp
  have haH' : ∀ j i, (alg34RoundStep uPref aPref st34).aHist j i =
      (alg2Step uPref aPref st2).1.hist j i := fun j i ↦ by
    dsimp only [alg34RoundStep]; exact haH_pt j i
  have huP' : ∀ i j, (alg34RoundStep uPref aPref st34).uProposed i j =
      (alg2Step uPref aPref st2).1.hist j i := fun i j ↦ by
    dsimp only [alg34RoundStep]; rw [huP i j, ← haH j i]; exact haH_pt j i
  have huAcc' : ∀ i j, (alg34RoundStep uPref aPref st34).uAcc i j =
      (alg2Step uPref aPref st2).1.prop i j := fun i j ↦ by
    rw [alg2Step_fst_prop]; dsimp only [alg34RoundStep]; rw [haH_eq]
  have hdel_eq : ((List.finRange N).any fun i ↦ (List.finRange K).any fun j ↦
      st34.aActive j i && !((alg34RoundStep uPref aPref st34).aActive j i)) =
      (alg2Step uPref aPref st2).2 := by
    have hpt : ∀ i j, (st34.aActive j i && !((alg34RoundStep uPref aPref st34).aActive j i)) =
        (st2.active i j && !((alg2Step uPref aPref st2).1.active i j)) := fun i j ↦ by
      rw [haA j i, haA' j i]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_finRange, true_and, hpt, alg2Step_snd_eq_true_iff,
      Bool.and_eq_true, Bool.not_eq_true']
  have hemp_eq : alg2HasEmptyUser (alg34RoundStep uPref aPref st34).uActive =
      alg2HasEmptyUser (alg2Step uPref aPref st2).1.active := by
    rw [alg2HasEmptyUser_def, alg2HasEmptyUser_def]
    congr 1; funext i; congr 1; funext j; rw [huA' i j]
  have hinj : ∀ i₁ i₂ j, (alg34RoundStep uPref aPref st34).uAcc i₁ j = true →
      (alg34RoundStep uPref aPref st34).uAcc i₂ j = true → i₁ = i₂ := by
    intro i₁ i₂ j h₁ h₂
    dsimp only [alg34RoundStep] at h₁ h₂
    simp only [Bool.and_eq_true, beq_iff_eq, filter_finRange_length_eq_one_iff] at h₁ h₂
    exact h₁.2.unique h₁.1 h₂.1
  exact ⟨⟨huA', haA', haH', huP', huAcc'⟩, hdel_eq, hemp_eq, rfl, hinj⟩

private theorem alg34Control_empty {N K : ℕ} {anyEmpty anyDeleted : Bool} {iter' : ℕ}
    {uProposed' uAcc' : Fin N → Fin K → Bool} (hemp : anyEmpty = true) :
    alg34Control (N := N) (K := K) anyEmpty anyDeleted iter' uProposed' uAcc' = (true, false) := by
  unfold alg34Control; simp [hemp]

private theorem alg34Control_deleted {N K : ℕ} {anyEmpty anyDeleted : Bool} {iter' : ℕ}
    {uProposed' uAcc' : Fin N → Fin K → Bool} (hemp : anyEmpty = false)
    (hdel : anyDeleted = true) :
    alg34Control (N := N) (K := K) anyEmpty anyDeleted iter' uProposed' uAcc' =
      if iter' == N ^ 2 + 1 then (true, false) else (false, false) := by
  unfold alg34Control; simp [hemp, hdel]

private theorem alg34Control_noDeleted {N K : ℕ} {anyEmpty anyDeleted : Bool} {iter' : ℕ}
    {uProposed' uAcc' : Fin N → Fin K → Bool} (hemp : anyEmpty = false)
    (hdel : anyDeleted = false) :
    alg34Control (N := N) (K := K) anyEmpty anyDeleted iter' uProposed' uAcc' =
      (true,
        ((List.finRange N).all fun i ↦ ((List.finRange K).filter fun j ↦ uAcc' i j).length == 1) &&
        ((List.finRange K).all fun j ↦
          !((List.finRange N).any fun i ↦ uProposed' i j) ||
            (List.finRange N).any fun i ↦ uAcc' i j)) := by
  unfold alg34Control; simp [hemp, hdel]

private def activeCard {N K : ℕ} (active : Fin N → Fin K → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin N × Fin K ↦ active p.1 p.2 = true).card

private theorem activeCard_step_lt {N K : ℕ} {uPref : Fin N → Fin K → Fin K → Bool}
    {aPref : Fin K → Fin N → Fin N → Bool} {st : Alg2State N K}
    (hdel : (alg2Step uPref aPref st).2 = true) :
    activeCard (alg2Step uPref aPref st).1.active < activeCard st.active := by
  obtain ⟨i₀, j₀, h0, h0'⟩ := alg2Step_snd_eq_true_iff.mp hdel
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [alg2Step_fst_active, Bool.and_eq_true, Bool.and_eq_true] at hp; exact hp.1.1
  · have hmem : (i₀, j₀) ∈ Finset.univ.filter fun p : Fin N × Fin K ↦ st.active p.1 p.2 = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
    rw [← heq] at hmem; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hmem] at h0'; cases h0'

private theorem alg2Loop_steps_pos {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (aPref : Fin K → Fin N → Fin N → Bool) (n : ℕ) (st : Alg2State N K) :
    1 ≤ (alg2Loop uPref aPref (n + 1) st).2 := by
  rw [alg2Loop_succ]; dsimp only; split_ifs <;> omega

private theorem alg34RoundStep_terminal_iff {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (aPref : Fin K → Fin N → Fin N → Bool) {st34 : Alg34State N K} {st2 : Alg2State N K}
    (h : Alg34Bisim st34 st2)
    (hemp : alg2HasEmptyUser (alg34RoundStep uPref aPref st34).uActive = false) :
    let st34' := alg34RoundStep uPref aPref st34
    let st2' := (alg2Step uPref aPref st2).1
    let userSing := (List.finRange N).all fun i ↦
      ((List.finRange K).filter fun j ↦ st34'.uAcc i j).length == 1
    let armCovered := (List.finRange K).all fun j ↦
      !((List.finRange N).any fun i ↦ st34'.uProposed i j) ||
        (List.finRange N).any fun i ↦ st34'.uAcc i j
    ((userSing && armCovered) = true ↔ (alg2Terminal? st2').isSome = true) ∧
      ((userSing && armCovered) = true →
        alg34StateMatch? { st34' with success := true } = alg2Terminal? st2') := by
  obtain ⟨hbis, _, hemp_eq, _, hinj34⟩ := alg34RoundStep_bisim uPref aPref h
  obtain ⟨_, _, _, huP', huAcc'⟩ := hbis
  set st34' := alg34RoundStep uPref aPref st34; set st2' := (alg2Step uPref aPref st2).1
  have hemp2 : ∀ i : Fin N, ∃ j : Fin K, st2'.active i j = true := by
    have hnot : ¬ ∃ i : Fin N, ∀ j : Fin K, st2'.active i j = false := by
      rw [← alg2HasEmptyUser_eq_true_iff, hemp_eq.symm.trans hemp]; decide
    push Not at hnot; intro i; obtain ⟨j, hj⟩ := hnot i; exact ⟨j, Bool.eq_true_of_not_eq_false hj⟩
  have hcond_iff : (((List.finRange N).all fun i ↦
        ((List.finRange K).filter fun j ↦ st34'.uAcc i j).length == 1) &&
      ((List.finRange K).all fun j ↦
        !((List.finRange N).any fun i ↦ st34'.uProposed i j) ||
          (List.finRange N).any fun i ↦ st34'.uAcc i j)) = true ↔
      ((∀ i : Fin N, ∃! j : Fin K, st2'.prop i j = true) ∧
        (∀ j : Fin K, (∃ i : Fin N, st2'.hist j i = true) →
          ∃ i : Fin N, st2'.prop i j = true)) := by
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, true_and,
      beq_iff_eq, huAcc', huP', filter_finRange_length_eq_one_iff, Bool.or_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, List.any_eq_true, or_iff_not_imp_left, not_not]
  have hinj2 : ∀ i₁ i₂ j, st2'.prop i₁ j = true → st2'.prop i₂ j = true → i₁ = i₂ :=
    fun i₁ i₂ j h₁ h₂ ↦ hinj34 i₁ i₂ j (huAcc' i₁ j ▸ h₁) (huAcc' i₂ j ▸ h₂)
  refine ⟨⟨fun hok ↦ ?_, fun hok ↦ ?_⟩, fun hok ↦ ?_⟩
  · obtain ⟨hsing, hcov⟩ := hcond_iff.mp hok
    let f : Fin N → Option (Fin K) := fun i ↦ (List.finRange K).find? fun j ↦ st2'.prop i j
    have hf : ∀ i j, f i = some j ↔ st2'.prop i j = true := fun i _ ↦
      find?_finRange_eq_some_iff_of_unique (hsing i)
    have hfinj : ∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂ :=
      fun i₁ i₂ j h₁ h₂ ↦ hinj2 i₁ i₂ j ((hf i₁ j).mp h₁) ((hf i₂ j).mp h₂)
    rw [(alg2Terminal?_eq_some_iff (M := mkPEquiv f hfinj)).mpr
      ⟨hemp2, hsing, hcov, hinj2, hf⟩]; rfl
  · obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp hok
    obtain ⟨_, hsing, hcov, _, _⟩ := alg2Terminal?_eq_some_iff.mp hM
    exact hcond_iff.mpr ⟨hsing, hcov⟩
  · obtain ⟨hsing, hcov⟩ := hcond_iff.mp hok
    let f : Fin N → Option (Fin K) := fun i ↦ (List.finRange K).find? fun j ↦ st2'.prop i j
    have hf : ∀ i j, f i = some j ↔ st2'.prop i j = true := fun i _ ↦
      find?_finRange_eq_some_iff_of_unique (hsing i)
    have hfinj : ∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂ :=
      fun i₁ i₂ j h₁ h₂ ↦ hinj2 i₁ i₂ j ((hf i₁ j).mp h₁) ((hf i₂ j).mp h₂)
    rw [(alg2Terminal?_eq_some_iff (M := mkPEquiv f hfinj)).mpr
      ⟨hemp2, hsing, hcov, hinj2, hf⟩]
    unfold alg34StateMatch?; dsimp only
    have hf_eq : (fun i ↦ (List.finRange K).find? fun j ↦ st34'.uAcc i j) = f := by
      funext i; congr 1; funext j; exact huAcc' i j
    simp only [ite_true]; split_ifs with hfinj'
    · rw [Option.some.injEq]
      refine PEquiv.ext fun i ↦ Option.ext fun j ↦ ?_
      change ((List.finRange K).find? fun j ↦ st34'.uAcc i j) = some j ↔ f i = some j
      rw [congrFun hf_eq i]
    · exact absurd (fun i₁ i₂ j h₁ h₂ ↦ hfinj i₁ i₂ j (hf_eq ▸ h₁) (hf_eq ▸ h₂)) hfinj'

private theorem alg34Loop_bisim {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (aPref : Fin K → Fin N → Fin N → Bool) :
    ∀ (f m : ℕ) (st34 : Alg34State N K) (st2 : Alg2State N K),
      Alg34Bisim st34 st2 → 1 ≤ f → st34.iter + f = N ^ 2 + 1 → activeCard st2.active < m →
      let res34 := alg34Loop uPref aPref f st34
      let res2 := alg2Loop uPref aPref m st2
      st34.iter < res34.iter ∧ res34.iter - st34.iter = min res2.2 f ∧ res34.restart = true ∧
        (res34.success = true ↔ res2.2 ≤ f ∧ (alg2Terminal? res2.1).isSome = true) ∧
        (res34.success = true → alg34StateMatch? res34 = alg2Terminal? res2.1)
  | 0, _, _, _, _, hf, _, _ => by omega
  | f' + 1, m, st34, st2, hbis, _, hsum, hm => by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    rw [alg34Loop, alg2Loop_succ]; dsimp only
    obtain ⟨hbis', hdel_eq, hemp_eq, hiter', _⟩ := alg34RoundStep_bisim uPref aPref hbis
    set st34' := alg34RoundStep uPref aPref st34; set res2 := alg2Step uPref aPref st2
    have hfl : (st34'.restart, st34'.success) = alg34Control (alg2HasEmptyUser st34'.uActive)
        ((List.finRange N).any fun i ↦ (List.finRange K).any fun j ↦
          st34.aActive j i && !(st34'.aActive j i))
        (st34.iter + 1) st34'.uProposed st34'.uAcc := rfl
    by_cases hemp : alg2HasEmptyUser st34'.uActive = true
    · have hemp2 : alg2HasEmptyUser res2.1.active = true := hemp_eq ▸ hemp
      rw [alg34Control_empty hemp] at hfl; obtain ⟨hrest, hsuc⟩ := Prod.mk.inj hfl
      have hterm : alg2Terminal? res2.1 = none := by
        cases hM : alg2Terminal? res2.1 with
        | none => rfl
        | some M =>
          obtain ⟨hact, _⟩ := alg2Terminal?_eq_some_iff.mp hM
          obtain ⟨i, hi⟩ := alg2HasEmptyUser_eq_true_iff.mp hemp2
          obtain ⟨j, hj⟩ := hact i; rw [hi j] at hj; cases hj
      simp [hrest, hsuc, hemp2, hiter', hterm]
    · have hemp_f : alg2HasEmptyUser st34'.uActive = false := Bool.eq_false_iff.mpr hemp
      have hemp2_f : alg2HasEmptyUser res2.1.active = false := hemp_eq ▸ hemp_f
      by_cases hdel : res2.2 = true
      · have hdel34 : ((List.finRange N).any fun i ↦ (List.finRange K).any fun j ↦
            st34.aActive j i && !(st34'.aActive j i)) = true := hdel_eq ▸ hdel
        have hstop2 : (!res2.2 || alg2HasEmptyUser res2.1.active) = false := by
          simp [hdel, hemp2_f]
        have hlt_card : activeCard res2.1.active < m' := by
          have := activeCard_step_lt hdel
          change activeCard res2.1.active < activeCard st2.active at this; omega
        obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m')
        have hpos2 : 1 ≤ (alg2Loop uPref aPref (m'' + 1) res2.1).2 :=
          alg2Loop_steps_pos uPref aPref m'' res2.1
        rw [alg34Control_deleted hemp_f hdel34] at hfl
        rcases Nat.eq_zero_or_pos f' with rfl | hf'_pos
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp; omega) h] at hfl
          obtain ⟨hrest, hsuc⟩ := Prod.mk.inj hfl
          simp only [hrest, ↓reduceIte, hiter', Nat.lt_add_one, hstop2, Bool.false_eq_true,
            hsuc, false_iff, not_and, true_and]
          refine ⟨by omega, fun hle ↦ by omega, fun h ↦ by cases h⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd (beq_iff_eq.mp h) (by omega)] at hfl
          obtain ⟨hrest, hsuc⟩ := Prod.mk.inj hfl
          have ih := alg34Loop_bisim uPref aPref f' (m'' + 1) st34' res2.1
            hbis' hf'_pos (by omega) hlt_card
          simp only [hrest, Bool.false_eq_true, ↓reduceIte, hstop2]
          rcases ih with ⟨hlt_ih, hdiff_ih, hrest_ih, hsuc_ih, hmat_ih⟩
          refine ⟨by omega, ?_, hrest_ih, ?_, hmat_ih⟩
          · rw [show (alg34Loop uPref aPref f' st34').iter - st34.iter =
                1 + ((alg34Loop uPref aPref f' st34').iter - st34'.iter) by omega,
              hdiff_ih]; omega
          · rw [hsuc_ih]; simp
      · have hdel_f : res2.2 = false := Bool.eq_false_iff.mpr hdel
        have hdel34_f : ((List.finRange N).any fun i ↦ (List.finRange K).any fun j ↦
            st34.aActive j i && !(st34'.aActive j i)) = false := hdel_eq ▸ hdel_f
        have hstop2 : (!res2.2 || alg2HasEmptyUser res2.1.active) = true := by simp [hdel_f]
        rw [alg34Control_noDeleted hemp_f hdel34_f] at hfl
        obtain ⟨hrest, hsuc⟩ := Prod.mk.inj hfl
        have hterm_iff := alg34RoundStep_terminal_iff uPref aPref hbis hemp_f
        simp only [hrest, ↓reduceIte, hstop2, hiter', Nat.lt_add_one, Nat.add_sub_cancel_left,
          true_and]
        refine ⟨by omega, ?_, fun hs ↦ ?_⟩
        · rw [hsuc, hterm_iff.1]; exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
        · have heq_st : st34' = { st34' with success := true } := by ext <;> simp [hs]
          rw [heq_st]; exact hterm_iff.2 (hsuc ▸ hs)

private theorem alg34PhaseRunBool_bisim {N K : ℕ} (PuB : Fin N → Fin K → Fin K → Bool)
    (PaB : Fin K → Fin N → Fin N → Bool) :
    let res34 := alg34PhaseRunBool PuB PaB
    let res2 := alg2Loop (userStrictPrefB PuB) (armStrictPrefB PaB) (N * K + 1) (alg2Init N K)
    1 ≤ res34.iter ∧ res34.iter ≤ N ^ 2 + 1 ∧ res34.iter = min res2.2 (N ^ 2 + 1) ∧
      res34.restart = true ∧
      (res34.success = true ↔ res2.2 ≤ N ^ 2 + 1 ∧ (alg2Terminal? res2.1).isSome = true) ∧
      (res34.success = true → alg34StateMatch? res34 = alg2Terminal? res2.1) := by
  have hcard : activeCard (alg2Init N K).active ≤ N * K := by
    rw [activeCard]
    calc (Finset.univ.filter fun p : Fin N × Fin K ↦ (alg2Init N K).active p.1 p.2 = true).card
        ≤ (Finset.univ : Finset (Fin N × Fin K)).card := Finset.card_filter_le _ _
      _ = N * K := by simp
  have h := alg34Loop_bisim (userStrictPrefB PuB) (armStrictPrefB PaB) (N ^ 2 + 1) (N * K + 1)
    (alg34Init N K) (alg2Init N K) (alg34Init_bisim N K) (by omega) (by simp) (by omega)
  change 0 < (alg34PhaseRunBool PuB PaB).iter ∧
    (alg34PhaseRunBool PuB PaB).iter - 0 = _ ∧ _ at h
  rw [Nat.pos_iff_ne_zero, Nat.sub_zero] at h
  exact ⟨Nat.one_le_iff_ne_zero.mpr h.1, h.2.1 ▸ Nat.min_le_right _ _, h.2.1, h.2.2⟩

/-- Every phase of Algorithms 3 & 4 executes at least `1` round. -/
theorem one_le_alg34PhaseLen {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) : 1 ≤ alg34PhaseLen Pu Pa := by
  classical
  rw [alg34PhaseLen, alg34PhaseRun_eq_bool]
  exact (alg34PhaseRunBool_bisim _ _).1

/-- Every phase of Algorithms 3 & 4 executes at most `N^2 + 1` rounds (`appendix_algo.tex:124`).
-/
theorem alg34PhaseLen_le_sq_add_one {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) : alg34PhaseLen Pu Pa ≤ N ^ 2 + 1 := by
  classical
  rw [alg34PhaseLen, alg34PhaseRun_eq_bool]
  exact (alg34PhaseRunBool_bisim _ _).2.1

/-- **Phase-length bisimulation**: `alg34PhaseLen Pu Pa = min (extendedGSSteps Pu Pa) (N^2 + 1)`.
-/
theorem alg34PhaseLen_eq_min_extendedGSSteps {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) :
    alg34PhaseLen Pu Pa = min (extendedGSSteps Pu Pa) (N ^ 2 + 1) := by
  classical
  rw [alg34PhaseLen, alg34PhaseRun_eq_bool, extendedGSSteps_eq_extendedGSStepsBool,
    extendedGSStepsBool_def]
  exact (alg34PhaseRunBool_bisim _ _).2.2.1

/-- **Matching bisimulation**: whenever a phase of Algorithms 3 & 4 ends with `success = true`,
its certified matching equals `extendedGS Pu Pa`. -/
theorem alg34PhaseMatch?_eq_extendedGS_of_success {N K : ℕ} {Pu : Fin N → Digraph (Fin K)}
    {Pa : Fin K → Digraph (Fin N)} (hs : alg34PhaseSuccess Pu Pa = true) :
    alg34PhaseMatch? Pu Pa = extendedGS Pu Pa := by
  classical
  rw [alg34PhaseSuccess, alg34PhaseRun_eq_bool] at hs
  rw [alg34PhaseMatch?, alg34PhaseRun_eq_bool, extendedGS_eq_extendedGSBool, extendedGSBool_def]
  exact (alg34PhaseRunBool_bisim _ _).2.2.2.2.2 hs

/-- Whenever `alg34PhaseSuccess Pu Pa = false`, `alg34PhaseMatch? Pu Pa = none`. -/
theorem alg34PhaseMatch?_eq_none_of_not_success {N K : ℕ} {Pu : Fin N → Digraph (Fin K)}
    {Pa : Fin K → Digraph (Fin N)} (hs : alg34PhaseSuccess Pu Pa = false) :
    alg34PhaseMatch? Pu Pa = none := by
  rw [alg34PhaseMatch?]; unfold alg34StateMatch?
  have hs' : (alg34PhaseRun Pu Pa).success = false := hs; simp [hs']

/-- Characterization of `alg34PhaseSuccess`: true iff `extendedGS` succeeds within `N^2 + 1` steps.
-/
theorem alg34PhaseSuccess_iff {N K : ℕ} {Pu : Fin N → Digraph (Fin K)}
    {Pa : Fin K → Digraph (Fin N)} :
    alg34PhaseSuccess Pu Pa = true ↔
      extendedGSSteps Pu Pa ≤ N ^ 2 + 1 ∧ (extendedGS Pu Pa).isSome = true := by
  classical
  rw [alg34PhaseSuccess, alg34PhaseRun_eq_bool, extendedGSSteps_eq_extendedGSStepsBool,
    extendedGSStepsBool_def, extendedGS_eq_extendedGSBool, extendedGSBool_def]
  exact (alg34PhaseRunBool_bisim _ _).2.2.2.2.1

/-- `(alg34PhaseMatch? Pu Pa).isSome` agrees with `alg34PhaseSuccess Pu Pa`. -/
theorem alg34PhaseMatch?_isSome_eq_success {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) :
    (alg34PhaseMatch? Pu Pa).isSome = alg34PhaseSuccess Pu Pa := by
  cases hs : alg34PhaseSuccess Pu Pa
  · simp [alg34PhaseMatch?_eq_none_of_not_success hs]
  · rw [alg34PhaseMatch?_eq_extendedGS_of_success hs]; exact (alg34PhaseSuccess_iff.mp hs).2

/-- **Super-stable phase outcome (`appendix_algo.tex:53, 95, 124`, Lemma 11.1)**: whenever
`(Pu, Pa)` is acyclic, `N ≤ K`, and `superStableMatchings Pu Pa` is nonempty, the decentralized
phase finishes with `alg34PhaseSuccess Pu Pa = true` and certifies `some M` with
`M ∈ superStableMatchings Pu Pa`. -/
theorem alg34_nonempty_superStable_phase_outcome {N K : ℕ} {Pu : Fin N → Digraph (Fin K)}
    {Pa : Fin K → Digraph (Fin N)} (hP : IsPartialRank Pu Pa) (hNK : N ≤ K)
    (hne : (superStableMatchings Pu Pa).Nonempty) :
    alg34PhaseSuccess Pu Pa = true ∧
      ∃ M : Fin N ≃. Fin K, alg34PhaseMatch? Pu Pa = some M ∧ M ∈ superStableMatchings Pu Pa := by
  have hsteps := extendedGSSteps_le_sq_add_one hP hNK hne
  have hisSome : (extendedGS Pu Pa).isSome = true := (extendedGS_complete hP hNK).mpr hne
  have hsuc : alg34PhaseSuccess Pu Pa = true := alg34PhaseSuccess_iff.mpr ⟨hsteps, hisSome⟩
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp hisSome
  exact ⟨hsuc, M, (alg34PhaseMatch?_eq_extendedGS_of_success hsuc).trans hM,
    extendedGS_sound hP hM⟩

end Algorithms34AndBisimulation

section DecentralizedProtocol

/-- Recursive starting round `t_s(ω)` of phase `s` under Algorithms 3 & 4 (`alg34PhaseLen`),
evaluated on the frozen UCB–LCB partial rankings at `t_s(ω)` (`appendix_algo.tex:53, 92, 124`).
-/
noncomputable def decPhaseStartOf {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) : ℕ → Ω → ℕ
  | 0, _ => 0
  | s + 1, ω =>
    let t := decPhaseStartOf m Y Ya s ω
    t + alg34PhaseLen (ucbLcbUserDag m Y t ω) (ucbLcbArmDag m Ya t ω)

@[simp] theorem decPhaseStartOf_zero {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (ω : Ω) :
    decPhaseStartOf m Y Ya 0 ω = 0 := by unfold decPhaseStartOf; rfl

@[simp] theorem decPhaseStartOf_succ {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (s : ℕ) (ω : Ω) :
    decPhaseStartOf m Y Ya (s + 1) ω =
      decPhaseStartOf m Y Ya s ω +
        alg34PhaseLen (ucbLcbUserDag m Y (decPhaseStartOf m Y Ya s ω) ω)
          (ucbLcbArmDag m Ya (decPhaseStartOf m Y Ya s ω) ω) := by
  conv_lhs => rw [decPhaseStartOf]

/-- Adaptive phase duration `len_s(ω)` of phase `s` in Algorithms 3 & 4 (`1 ≤ len_s(ω) ≤ N^2 + 1`).
-/
noncomputable def decPhaseLenOf {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (s : ℕ) (ω : Ω) : ℕ :=
  alg34PhaseLen (ucbLcbUserDag m Y (decPhaseStartOf m Y Ya s ω) ω)
    (ucbLcbArmDag m Ya (decPhaseStartOf m Y Ya s ω) ω)

theorem decPhaseLenOf_apply {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (s : ℕ) (ω : Ω) :
    decPhaseLenOf m Y Ya s ω =
      alg34PhaseLen (ucbLcbUserDag m Y (decPhaseStartOf m Y Ya s ω) ω)
        (ucbLcbArmDag m Ya (decPhaseStartOf m Y Ya s ω) ω) := by
  unfold decPhaseLenOf; rfl

theorem decPhaseLenOf_bounds {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (s : ℕ) (ω : Ω) :
    1 ≤ decPhaseLenOf m Y Ya s ω ∧ decPhaseLenOf m Y Ya s ω ≤ N ^ 2 + 1 :=
  ⟨one_le_alg34PhaseLen _ _, alg34PhaseLen_le_sq_add_one _ _⟩

theorem adaptivePhaseStart_decPhaseLenOf {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (s : ℕ) (ω : Ω) :
    adaptivePhaseStart (decPhaseLenOf m Y Ya) s ω = decPhaseStartOf m Y Ya s ω := by
  induction s with
  | zero => exact adaptivePhaseStart_zero _ _
  | succ s ih => simp only [adaptivePhaseStart_succ, decPhaseStartOf, decPhaseLenOf, ih]

/-- Global `success` flag at the end of phase `s` in Algorithms 3 & 4 (`appendix_algo.tex:124`).
-/
noncomputable def decPhaseSuccess {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (s : ℕ) (ω : Ω) : Bool :=
  alg34PhaseSuccess (ucbLcbUserDag m Y (decPhaseStartOf m Y Ya s ω) ω)
    (ucbLcbArmDag m Ya (decPhaseStartOf m Y Ya s ω) ω)

theorem decPhaseSuccess_apply {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (s : ℕ) (ω : Ω) :
    decPhaseSuccess m Y Ya s ω =
      alg34PhaseSuccess (ucbLcbUserDag m Y (decPhaseStartOf m Y Ya s ω) ω)
        (ucbLcbArmDag m Ya (decPhaseStartOf m Y Ya s ω) ω) := by
  unfold decPhaseSuccess; rfl

/-- Phase exploration indicator `explore(s, ω)`: `true` in phase `0`, and `!decPhaseSuccess s ω`
in phase `s + 1` (`appendix_algo.tex:53, 88, 93`). -/
noncomputable def decPhaseExplore {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) : ℕ → Ω → Bool
  | 0, _ => true
  | s + 1, ω => !(decPhaseSuccess m Y Ya s ω)

@[simp] theorem decPhaseExplore_zero {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (ω : Ω) :
    decPhaseExplore m Y Ya 0 ω = true := by unfold decPhaseExplore; rfl

@[simp] theorem decPhaseExplore_succ {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (s : ℕ) (ω : Ω) :
    decPhaseExplore m Y Ya (s + 1) ω = !(decPhaseSuccess m Y Ya s ω) := by
  unfold decPhaseExplore; rfl

/-- Cumulative exploration counter `τ_ex` before round `r` under Algorithms 3 & 4
(`appendix_algo.tex:49, 72, 105`). -/
noncomputable def decExploreCount {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (r : ℕ) (ω : Ω) : ℕ :=
  ∑ k ∈ Finset.range r,
    if decPhaseExplore m Y Ya (adaptivePhaseIndex (decPhaseLenOf m Y Ya) k ω) ω then 1 else 0

theorem decExploreCount_apply {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (r : ℕ) (ω : Ω) :
    decExploreCount m Y Ya r ω = ∑ k ∈ Finset.range r,
      if decPhaseExplore m Y Ya (adaptivePhaseIndex (decPhaseLenOf m Y Ya) k ω) ω then 1 else 0 :=
  by unfold decExploreCount; rfl

@[simp] theorem decExploreCount_zero {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (ω : Ω) :
    decExploreCount m Y Ya 0 ω = 0 := by rw [decExploreCount_apply, Finset.sum_range_zero]

theorem decExploreCount_succ {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (r : ℕ) (ω : Ω) :
    decExploreCount m Y Ya (r + 1) ω = decExploreCount m Y Ya r ω +
      if decPhaseExplore m Y Ya (adaptivePhaseIndex (decPhaseLenOf m Y Ya) r ω) ω then 1 else 0 :=
  by rw [decExploreCount_apply, decExploreCount_apply, Finset.sum_range_succ]

theorem decExploreCount_mono {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (ω : Ω) :
    decExploreCount m Y Ya r₁ ω ≤ decExploreCount m Y Ya r₂ ω :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hr)

theorem decExploreCount_sub_le {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (ω : Ω) :
    decExploreCount m Y Ya r₂ ω - decExploreCount m Y Ya r₁ ω ≤ r₂ - r₁ := by
  rw [decExploreCount_apply, decExploreCount_apply,
    ← Finset.sum_sdiff (Finset.range_mono hr), Nat.add_sub_cancel]
  calc ∑ k ∈ Finset.range r₂ \ Finset.range r₁,
        (if decPhaseExplore m Y Ya (adaptivePhaseIndex (decPhaseLenOf m Y Ya) k ω) ω
          then 1 else 0)
      ≤ ∑ _k ∈ Finset.range r₂ \ Finset.range r₁, (1 : ℕ) :=
        Finset.sum_le_sum fun k _ ↦ by split_ifs <;> omega
    _ = r₂ - r₁ := by simp [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.range_mono hr)]

/-- Protocol predicate `IsDecentralizedExec` faithfully encoding Algorithms 3 & 4 round-by-round
(`appendix_algo.tex:45–125`, `decentralized.tex:1–16`). -/
def IsDecentralizedExec {Ω : Type*} {N K : ℕ} [NeZero K] (hNK : N ≤ K)
    (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) : Prop :=
  ∀ (r : ℕ) (ω : Ω), m r ω =
    match adaptivePhaseIndex (decPhaseLenOf m Y Ya) r ω with
    | 0 => exploreMatching N K hNK (decExploreCount m Y Ya r ω)
    | s' + 1 =>
      let Pu := ucbLcbUserDag m Y (decPhaseStartOf m Y Ya s' ω) ω
      let Pa := ucbLcbArmDag m Ya (decPhaseStartOf m Y Ya s' ω) ω
      match alg34PhaseSuccess Pu Pa, alg34PhaseMatch? Pu Pa with
      | true, some M => M
      | _, _ => exploreMatching N K hNK (decExploreCount m Y Ya r ω)

theorem isDecentralizedExec_def {Ω : Type*} {N K : ℕ} [NeZero K] (hNK : N ≤ K)
    (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) :
    IsDecentralizedExec hNK m Y Ya = (∀ (r : ℕ) (ω : Ω), m r ω =
      match adaptivePhaseIndex (decPhaseLenOf m Y Ya) r ω with
      | 0 => exploreMatching N K hNK (decExploreCount m Y Ya r ω)
      | s' + 1 =>
        let Pu := ucbLcbUserDag m Y (decPhaseStartOf m Y Ya s' ω) ω
        let Pa := ucbLcbArmDag m Ya (decPhaseStartOf m Y Ya s' ω) ω
        match alg34PhaseSuccess Pu Pa, alg34PhaseMatch? Pu Pa with
        | true, some M => M
        | _, _ => exploreMatching N K hNK (decExploreCount m Y Ya r ω)) := by
  unfold IsDecentralizedExec; rfl

theorem isDecentralizedExec_iff {Ω : Type*} {N K : ℕ} [NeZero K] {hNK : N ≤ K}
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ} :
    IsDecentralizedExec hNK m Y Ya ↔ (∀ (r : ℕ) (ω : Ω), m r ω =
      match adaptivePhaseIndex (decPhaseLenOf m Y Ya) r ω with
      | 0 => exploreMatching N K hNK (decExploreCount m Y Ya r ω)
      | s' + 1 =>
        let Pu := ucbLcbUserDag m Y (decPhaseStartOf m Y Ya s' ω) ω
        let Pa := ucbLcbArmDag m Ya (decPhaseStartOf m Y Ya s' ω) ω
        match alg34PhaseSuccess Pu Pa, alg34PhaseMatch? Pu Pa with
        | true, some M => M
        | _, _ => exploreMatching N K hNK (decExploreCount m Y Ya r ω)) := by
  rw [isDecentralizedExec_def]

/-- Causal prefix congruence for Algorithms 3 & 4: agreeing on all rounds `< r` forces identical
UCB–LCB partial ranks on `≤ r`, phase start times `≤ r`, phase indices on `≤ r`, and exploration
counters at `r`. -/
theorem decUcbLcb_congr_of_lt {Ω₁ Ω₂ : Type*} {N K : ℕ}
    {m₁ : ℕ → Ω₁ → (Fin N ≃. Fin K)} {m₂ : ℕ → Ω₂ → (Fin N ≃. Fin K)}
    {Y₁ : ℕ → Fin N → Ω₁ → ℝ} {Y₂ : ℕ → Fin N → Ω₂ → ℝ}
    {Ya₁ : ℕ → Fin K → Ω₁ → ℝ} {Ya₂ : ℕ → Fin K → Ω₂ → ℝ} {r : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hm : ∀ k < r, m₁ k ω₁ = m₂ k ω₂) (hY : ∀ k < r, ∀ i, Y₁ k i ω₁ = Y₂ k i ω₂)
    (hYa : ∀ k < r, ∀ j, Ya₁ k j ω₁ = Ya₂ k j ω₂) :
    (∀ k ≤ r, ucbLcbUserDag m₁ Y₁ k ω₁ = ucbLcbUserDag m₂ Y₂ k ω₂) ∧
      (∀ k ≤ r, ucbLcbArmDag m₁ Ya₁ k ω₁ = ucbLcbArmDag m₂ Ya₂ k ω₂) ∧
      (∀ s, decPhaseStartOf m₁ Y₁ Ya₁ s ω₁ ≤ r ∨ decPhaseStartOf m₂ Y₂ Ya₂ s ω₂ ≤ r →
        decPhaseStartOf m₁ Y₁ Ya₁ s ω₁ = decPhaseStartOf m₂ Y₂ Ya₂ s ω₂) ∧
      (∀ k ≤ r, adaptivePhaseIndex (decPhaseLenOf m₁ Y₁ Ya₁) k ω₁ =
        adaptivePhaseIndex (decPhaseLenOf m₂ Y₂ Ya₂) k ω₂) ∧
      decExploreCount m₁ Y₁ Ya₁ r ω₁ = decExploreCount m₂ Y₂ Ya₂ r ω₂ := by
  have hc : ∀ k ≤ r, ∀ i j, pullCount m₁ k i j ω₁ = pullCount m₂ k i j ω₂ := fun k hk i j ↦ by
    rw [pullCount_apply, pullCount_apply]
    exact Finset.sum_congr rfl fun t ht ↦ by rw [hm t (lt_of_lt_of_le (Finset.mem_range.mp ht) hk)]
  have hu : ∀ k ≤ r, ∀ i j, empUserSum m₁ Y₁ k i j ω₁ = empUserSum m₂ Y₂ k i j ω₂ :=
    fun k hk i j ↦ by
      rw [empUserSum_apply, empUserSum_apply]
      exact Finset.sum_congr rfl fun t ht ↦ by
        have ht' := lt_of_lt_of_le (Finset.mem_range.mp ht) hk; rw [hm t ht', hY t ht' i]
  have ha : ∀ k ≤ r, ∀ j i, empArmSum m₁ Ya₁ k j i ω₁ = empArmSum m₂ Ya₂ k j i ω₂ :=
    fun k hk j i ↦ by
      rw [empArmSum_apply, empArmSum_apply]
      exact Finset.sum_congr rfl fun t ht ↦ by
        have ht' := lt_of_lt_of_le (Finset.mem_range.mp ht) hk; rw [hm t ht', hYa t ht' j]
  have hud : ∀ k ≤ r, ucbLcbUserDag m₁ Y₁ k ω₁ = ucbLcbUserDag m₂ Y₂ k ω₂ := fun k hk ↦ by
    funext i; ext j' j
    simp only [ucbLcbUserDag_adj, userUCB_apply, userLCB_apply, empUserMean_apply, hc k hk, hu k hk]
  have had : ∀ k ≤ r, ucbLcbArmDag m₁ Ya₁ k ω₁ = ucbLcbArmDag m₂ Ya₂ k ω₂ := fun k hk ↦ by
    funext j; ext i' i
    simp only [ucbLcbArmDag_adj, armUCB_apply, armLCB_apply, empArmMean_apply, hc k hk, ha k hk]
  have hst_eq : ∀ s, decPhaseStartOf m₁ Y₁ Ya₁ s ω₁ ≤ r ∨ decPhaseStartOf m₂ Y₂ Ya₂ s ω₂ ≤ r →
      decPhaseStartOf m₁ Y₁ Ya₁ s ω₁ = decPhaseStartOf m₂ Y₂ Ya₂ s ω₂ := by
    intro s; induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hle
      have h1 : 1 ≤ alg34PhaseLen (ucbLcbUserDag m₁ Y₁ (decPhaseStartOf m₁ Y₁ Ya₁ s ω₁) ω₁)
          (ucbLcbArmDag m₁ Ya₁ (decPhaseStartOf m₁ Y₁ Ya₁ s ω₁) ω₁) := one_le_alg34PhaseLen _ _
      have h2 : 1 ≤ alg34PhaseLen (ucbLcbUserDag m₂ Y₂ (decPhaseStartOf m₂ Y₂ Ya₂ s ω₂) ω₂)
          (ucbLcbArmDag m₂ Ya₂ (decPhaseStartOf m₂ Y₂ Ya₂ s ω₂) ω₂) := one_le_alg34PhaseLen _ _
      have hprev : decPhaseStartOf m₁ Y₁ Ya₁ s ω₁ ≤ r ∨
          decPhaseStartOf m₂ Y₂ Ya₂ s ω₂ ≤ r := by simp only [decPhaseStartOf] at hle; omega
      have heq := ih hprev
      have hts_le : decPhaseStartOf m₁ Y₁ Ya₁ s ω₁ ≤ r := by
        simp only [decPhaseStartOf] at hle; omega
      simp only [decPhaseStartOf, ← heq, hud _ hts_le, had _ hts_le]
  have hpi : ∀ k ≤ r, adaptivePhaseIndex (decPhaseLenOf m₁ Y₁ Ya₁) k ω₁ =
      adaptivePhaseIndex (decPhaseLenOf m₂ Y₂ Ya₂) k ω₂ := fun k hk ↦ by
    set s := adaptivePhaseIndex (decPhaseLenOf m₁ Y₁ Ya₁) k ω₁
    have hlo1 : decPhaseStartOf m₁ Y₁ Ya₁ s ω₁ ≤ k := by
      rw [← adaptivePhaseStart_decPhaseLenOf]
      exact adaptivePhaseStart_adaptivePhaseIndex_le
        (fun u ω' ↦ (decPhaseLenOf_bounds m₁ Y₁ Ya₁ u ω').1) k ω₁
    have hhi1 : k < decPhaseStartOf m₁ Y₁ Ya₁ (s + 1) ω₁ := by
      rw [← adaptivePhaseStart_decPhaseLenOf]
      exact lt_adaptivePhaseStart_adaptivePhaseIndex_succ
        (fun u ω' ↦ (decPhaseLenOf_bounds m₁ Y₁ Ya₁ u ω').1) k ω₁
    have hts1 : decPhaseStartOf m₁ Y₁ Ya₁ s ω₁ ≤ r := hlo1.trans hk
    have hlo2 : adaptivePhaseStart (decPhaseLenOf m₂ Y₂ Ya₂) s ω₂ ≤ k := by
      rw [adaptivePhaseStart_decPhaseLenOf, ← hst_eq s (Or.inl hts1)]; exact hlo1
    have hhi2 : k < adaptivePhaseStart (decPhaseLenOf m₂ Y₂ Ya₂) (s + 1) ω₂ := by
      rw [adaptivePhaseStart_decPhaseLenOf]
      have hsucc : decPhaseStartOf m₁ Y₁ Ya₁ (s + 1) ω₁ =
          decPhaseStartOf m₂ Y₂ Ya₂ (s + 1) ω₂ := by
        simp only [decPhaseStartOf, ← hst_eq s (Or.inl hts1), hud _ hts1, had _ hts1]
      exact hsucc ▸ hhi1
    exact (adaptivePhaseIndex_eq_of_bounds
      (fun u ω' ↦ (decPhaseLenOf_bounds m₂ Y₂ Ya₂ u ω').1) hlo2 hhi2).symm
  refine ⟨hud, had, hst_eq, hpi, ?_⟩
  simp only [decExploreCount_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < r := Finset.mem_range.mp hk
  rw [hpi k hk_lt.le]
  cases hs : adaptivePhaseIndex (decPhaseLenOf m₂ Y₂ Ya₂) k ω₂ with
  | zero => simp
  | succ s' =>
    have hle_k : adaptivePhaseStart (decPhaseLenOf m₂ Y₂ Ya₂) (s' + 1) ω₂ ≤ k := by
      have h := adaptivePhaseStart_adaptivePhaseIndex_le
        (fun u ω' ↦ (decPhaseLenOf_bounds m₂ Y₂ Ya₂ u ω').1) k ω₂
      rwa [hs] at h
    have hlt2 : adaptivePhaseStart (decPhaseLenOf m₂ Y₂ Ya₂) s' ω₂ < k :=
      lt_of_lt_of_le (adaptivePhaseStart_strictMono
        (fun u ω' ↦ (decPhaseLenOf_bounds m₂ Y₂ Ya₂ u ω').1) (Nat.lt_succ_self s') ω₂) hle_k
    have hts2 : decPhaseStartOf m₂ Y₂ Ya₂ s' ω₂ < r := by
      rw [← adaptivePhaseStart_decPhaseLenOf]; exact hlt2.trans hk_lt
    have heq := hst_eq s' (Or.inr hts2.le)
    simp only [decPhaseExplore_succ, decPhaseSuccess, heq, hud _ hts2.le, had _ hts2.le]

/-- Canonical recursive execution `decentralizedExec hNK Y Ya` realizing Algorithms 3 & 4
round-by-round for any observation processes `(Y, Ya)`. -/
noncomputable def decentralizedExec {Ω : Type*} {N K : ℕ} [NeZero K] (hNK : N ≤ K)
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (r : ℕ) (ω : Ω) : Fin N ≃. Fin K :=
  let prev : ℕ → Ω → (Fin N ≃. Fin K) := fun k ω' ↦
    if _ : k < r then decentralizedExec hNK Y Ya k ω' else exploreMatching N K hNK 0
  match adaptivePhaseIndex (decPhaseLenOf prev Y Ya) r ω with
  | 0 => exploreMatching N K hNK (decExploreCount prev Y Ya r ω)
  | s' + 1 =>
    let Pu := ucbLcbUserDag prev Y (decPhaseStartOf prev Y Ya s' ω) ω
    let Pa := ucbLcbArmDag prev Ya (decPhaseStartOf prev Y Ya s' ω) ω
    match alg34PhaseSuccess Pu Pa, alg34PhaseMatch? Pu Pa with
    | true, some M => M
    | _, _ => exploreMatching N K hNK (decExploreCount prev Y Ya r ω)
termination_by r

/-- `decentralizedExec` satisfies `IsDecentralizedExec` for all observation processes `(Y, Ya)`.
-/
theorem isDecentralizedExec_decentralizedExec {Ω : Type*} {N K : ℕ} [NeZero K] (hNK : N ≤ K)
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) :
    IsDecentralizedExec hNK (decentralizedExec hNK Y Ya) Y Ya := fun r ω ↦ by
  let m := decentralizedExec hNK Y Ya
  let prev : ℕ → Ω → (Fin N ≃. Fin K) := fun k ω' ↦
    if _ : k < r then m k ω' else exploreMatching N K hNK 0
  obtain ⟨hud, had, hst, hpi, hexp⟩ := decUcbLcb_congr_of_lt (m₁ := prev) (m₂ := m)
    (Y₁ := Y) (Y₂ := Y) (Ya₁ := Ya) (Ya₂ := Ya) (r := r) (ω₁ := ω) (ω₂ := ω)
    (fun k hk ↦ dite_eq_left hk) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  conv_lhs => rw [decentralizedExec]
  change (match adaptivePhaseIndex (decPhaseLenOf prev Y Ya) r ω with
    | 0 => exploreMatching N K hNK (decExploreCount prev Y Ya r ω)
    | s' + 1 =>
      let Pu := ucbLcbUserDag prev Y (decPhaseStartOf prev Y Ya s' ω) ω
      let Pa := ucbLcbArmDag prev Ya (decPhaseStartOf prev Y Ya s' ω) ω
      match alg34PhaseSuccess Pu Pa, alg34PhaseMatch? Pu Pa with
      | true, some M => M
      | _, _ => exploreMatching N K hNK (decExploreCount prev Y Ya r ω)) = _
  rw [hpi r le_rfl, hexp]
  cases hs : adaptivePhaseIndex (decPhaseLenOf m Y Ya) r ω with
  | zero => rfl
  | succ s' =>
    have hlt : decPhaseStartOf m Y Ya s' ω < r := by
      rw [← adaptivePhaseStart_decPhaseLenOf]
      exact adaptivePhaseStart_pred_lt (fun u ω' ↦ (decPhaseLenOf_bounds m Y Ya u ω').1) hs
    have heq := hst s' (Or.inr hlt.le)
    simp only [heq, hud _ hlt.le, had _ hlt.le]; rfl

private theorem exists_decExploreCount_eq_of_lt {Ω : Type*} {N K : ℕ}
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    {ω : Ω} : ∀ {r t : ℕ}, t < decExploreCount m Y Ya r ω →
      ∃ k < r, decPhaseExplore m Y Ya (adaptivePhaseIndex (decPhaseLenOf m Y Ya) k ω) ω = true ∧
        decExploreCount m Y Ya k ω = t
  | 0, _, ht => by rw [decExploreCount_zero] at ht; omega
  | r + 1, t, ht => by
    rw [decExploreCount_succ] at ht
    by_cases hexp :
        decPhaseExplore m Y Ya (adaptivePhaseIndex (decPhaseLenOf m Y Ya) r ω) ω = true
    · simp only [eq_true hexp, ite_true] at ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · obtain ⟨k, hkr, hk1, hk2⟩ := exists_decExploreCount_eq_of_lt hlt
        exact ⟨k, Nat.lt_succ_of_lt hkr, hk1, hk2⟩
      · exact ⟨r, Nat.lt_succ_self r, hexp, rfl⟩
    · simp only [eq_false hexp, ite_false, add_zero] at ht
      obtain ⟨k, hkr, hk1, hk2⟩ := exists_decExploreCount_eq_of_lt ht
      exact ⟨k, Nat.lt_succ_of_lt hkr, hk1, hk2⟩

/-- Under `IsDecentralizedExec` (`N ≤ K`), after `r` completed rounds every `(i, j)` pair has been
pulled at least `⌊decExploreCount / K⌋` times (`appendix_upper.tex:179–214`). -/
theorem pullCount_ge_div_of_isDecentralizedExec {Ω : Type*} {N K : ℕ} [NeZero K]
    {hNK : N ≤ K} {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    (hm : IsDecentralizedExec hNK m Y Ya) (r : ℕ) (ω : Ω) (i : Fin N) (j : Fin K) :
    decExploreCount m Y Ya r ω / K ≤ pullCount m r i j ω := by
  classical
  have hKpos : 0 < K := NeZero.pos K; have hiK : i.1 < K := lt_of_lt_of_le i.2 hNK
  let d : ℕ := (j.1 + K - i.1) % K
  have hd_mod : (i.1 + d) % K = j.1 := by
    dsimp only [d]; rw [Nat.add_mod_mod, show i.1 + (j.1 + K - i.1) = j.1 + K by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hspec : ∀ q : Fin (decExploreCount m Y Ya r ω / K),
      ∃ k < r, decPhaseExplore m Y Ya (adaptivePhaseIndex (decPhaseLenOf m Y Ya) k ω) ω = true ∧
        decExploreCount m Y Ya k ω = q.1 * K + d := fun q ↦ by
    apply exists_decExploreCount_eq_of_lt
    have h1 : q.1 * K + d < (q.1 + 1) * K := by
      have := Nat.mod_lt (j.1 + K - i.1) hKpos; rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le (h1.trans_le (Nat.mul_le_mul_right K q.2)) (Nat.div_mul_le_self _ K)
  let pick : Fin (decExploreCount m Y Ya r ω / K) → ℕ := fun q ↦ (hspec q).choose
  let S : Finset ℕ := (Finset.range r).filter fun k ↦ m k ω i = some j
  have hpick_mem : ∀ q, pick q ∈ S := fun q ↦ by
    obtain ⟨hkr, hexp, hcnt⟩ := (hspec q).choose_spec
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkr, ?_⟩
    have hm_q := (isDecentralizedExec_iff.mp hm) (pick q) ω
    have hmod : (i.1 + (q.1 * K + d)) % K = j.1 := by
      rw [show i.1 + (q.1 * K + d) = K * q.1 + (i.1 + d) by ring, Nat.mul_add_mod, hd_mod]
    cases hs : adaptivePhaseIndex (decPhaseLenOf m Y Ya) (pick q) ω with
    | zero =>
      rw [hs] at hm_q; rw [hm_q, exploreMatching_apply, hcnt, Option.some.injEq, Fin.ext_iff]
      exact hmod
    | succ s' =>
      rw [hs] at hexp hm_q
      have hsuc : alg34PhaseSuccess (ucbLcbUserDag m Y (decPhaseStartOf m Y Ya s' ω) ω)
          (ucbLcbArmDag m Ya (decPhaseStartOf m Y Ya s' ω) ω) = false := by
        simpa [decPhaseExplore_succ, decPhaseSuccess] using hexp
      dsimp only at hm_q; rw [hsuc] at hm_q
      rw [hm_q, exploreMatching_apply, hcnt, Option.some.injEq, Fin.ext_iff]; exact hmod
  have hpick_inj : Function.Injective pick := fun q₁ q₂ hq ↦ by
    have heq := (hspec q₁).choose_spec.2.2.symm.trans
      ((congrArg (fun k ↦ decExploreCount m Y Ya k ω) hq).trans (hspec q₂).choose_spec.2.2)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hKpos (by omega))
  have hcard : decExploreCount m Y Ya r ω / K ≤ S.card := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective
      (fun q ↦ (⟨pick q, hpick_mem q⟩ : S)) fun q₁ q₂ h ↦ hpick_inj (congrArg Subtype.val h)
  exact (by rw [pullCount_apply, Finset.card_filter] : pullCount m r i j ω = S.card) ▸ hcard

end DecentralizedProtocol

end Papers.arxiv_2506_15926
