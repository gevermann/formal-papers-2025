module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip de Bruin, Marjan van den Akker,
   Kunal Kumar, Lisanne Heuseveldt, "Integrated Airline Fleet and Crew Recovery through Local
   Search", arXiv:2505.04274, https://arxiv.org/abs/2505.04274. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04274.TailMIP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Appendix A: Tail MIP Chain Extraction and Schedule Equivalence (`arXiv:2505.04274`)

Forward chain extraction and converse schedule-to-MIP equivalence for the Appendix A
connection-network tail recovery MIP (`7_tail_mip.tex`), together
with concrete feasibility verification on the KLM Figure 1 reference schedule.

## Main declarations

- **Connection network arcs**: `tailTaskStart`, `tailTaskEnd`, `tailTaskAuthorized`,
  `tailMipConnectionArcs`.
- **Forward chain extraction**: `tailMip_extract_chains_and_tail_feasibility`.
- **Converse schedule-to-MIP equivalence**: `tailMipFeasible_of_tailSchedule`,
  `tailMipFeasible_connectionArcs_of_tailSchedule`.
- **Figure 1 MIP feasibility check**: `klmFigure1Schedule_isTailMipFeasible`.

## Source correspondence

- `7_tail_mip.tex`: lines 6–78, Appendix A, Eqs. (3)–(12) (connection network $G = (V, A)$ with
  source $s$ and sink $t$, unit-flow chains per tail, and equivalence with tail-only schedules,
  using the extended `Bool ⊕ (F ⊕ M)` node summation and bound tail index `r = (inst.maint m).tail`
  from `TailMIP.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2505_04274

/-! ### Chain Extraction and Equivalence to Tail-Only Feasibility -/

section ChainEquivalence

variable {F T C M P : Type*}

/-- Effective start time of activity `u : F ⊕ M` under delay vector `d : F → ℝ`. -/
def tailTaskStart (inst : RecoveryInstance F T C M P) (d : F → ℝ) : (F ⊕ M) → ℝ
  | Sum.inl f => (inst.flight f).dep + d f
  | Sum.inr m => (inst.maint m).startTime

lemma tailTaskStart_def (inst : RecoveryInstance F T C M P) (d : F → ℝ) (u : F ⊕ M) :
    tailTaskStart inst d u = match u with
      | Sum.inl f => (inst.flight f).dep + d f
      | Sum.inr m => (inst.maint m).startTime := rfl

@[simp, grind =]
lemma tailTaskStart_inl (inst : RecoveryInstance F T C M P) (d : F → ℝ) (f : F) :
    tailTaskStart inst d (Sum.inl f) = (inst.flight f).dep + d f := rfl

@[simp, grind =]
lemma tailTaskStart_inr (inst : RecoveryInstance F T C M P) (d : F → ℝ) (m : M) :
    tailTaskStart inst d (Sum.inr m) = (inst.maint m).startTime := rfl

/-- Effective end time of activity `u : F ⊕ M` under delay vector `d : F → ℝ`. -/
def tailTaskEnd (inst : RecoveryInstance F T C M P) (d : F → ℝ) : (F ⊕ M) → ℝ
  | Sum.inl f => (inst.flight f).arr + d f
  | Sum.inr m => (inst.maint m).endTime

lemma tailTaskEnd_def (inst : RecoveryInstance F T C M P) (d : F → ℝ) (u : F ⊕ M) :
    tailTaskEnd inst d u =
      match u with | Sum.inl f => (inst.flight f).arr + d f | Sum.inr m => (inst.maint m).endTime :=
  rfl

@[simp, grind =]
lemma tailTaskEnd_inl (inst : RecoveryInstance F T C M P) (d : F → ℝ) (f : F) :
    tailTaskEnd inst d (Sum.inl f) = (inst.flight f).arr + d f := rfl

@[simp, grind =]
lemma tailTaskEnd_inr (inst : RecoveryInstance F T C M P) (d : F → ℝ) (m : M) :
    tailTaskEnd inst d (Sum.inr m) = (inst.maint m).endTime := rfl

/-- Tail-activity authorization predicate: tail `r` is authorized at both endpoints of flight `f`,
or maintenance task `m` is assigned to tail `r`. -/
def tailTaskAuthorized (inst : RecoveryInstance F T C M P) (r : T) : (F ⊕ M) → Prop
  | Sum.inl f =>
    (inst.flight f).orig ∈ (inst.tail r).authorizedAirports ∧
      (inst.flight f).dest ∈ (inst.tail r).authorizedAirports
  | Sum.inr m => (inst.maint m).tail = r

@[simp, grind =]
lemma tailTaskAuthorized_inl (inst : RecoveryInstance F T C M P) (r : T) (f : F) :
    tailTaskAuthorized inst r (Sum.inl f) ↔
      (inst.flight f).orig ∈ (inst.tail r).authorizedAirports ∧
        (inst.flight f).dest ∈ (inst.tail r).authorizedAirports := Iff.rfl

@[simp, grind =]
lemma tailTaskAuthorized_inr (inst : RecoveryInstance F T C M P) (r : T) (m : M) :
    tailTaskAuthorized inst r (Sum.inr m) ↔ (inst.maint m).tail = r := Iff.rfl

/-- Canonical airport-continuity and boundary-compatibility arc relation on `Bool ⊕ (F ⊕ M)`
for recovery instance `inst`. -/
def tailMipConnectionArcs (inst : RecoveryInstance F T C M P) (u v : Bool ⊕ (F ⊕ M)) : Prop :=
  match u, v with
  | Sum.inl false, Sum.inl true =>
    ∃ r : T, (inst.tail r).initStartAirport = (inst.tail r).initEndAirport
  | Sum.inl false, Sum.inr a =>
    ∃ r : T, taskOrig inst a = (inst.tail r).initStartAirport ∧ tailTaskAuthorized inst r a
  | Sum.inr a, Sum.inl true =>
    ∃ r : T, taskDest inst a = (inst.tail r).initEndAirport ∧ tailTaskAuthorized inst r a
  | Sum.inr a, Sum.inr b => taskDest inst a = taskOrig inst b
  | _, _ => False

@[simp, grind =]
lemma tailMipConnectionArcs_inr_inr (inst : RecoveryInstance F T C M P) (a b : F ⊕ M) :
    tailMipConnectionArcs inst (Sum.inr a) (Sum.inr b) ↔ taskDest inst a = taskOrig inst b :=
  Iff.rfl

private lemma nodup_chain_prefix_of_isChainArc {J : Type*} {L₁ L₂ : List J} (h2 : L₂.Nodup)
    (harc : ∀ u v : Bool ⊕ J, Scheduling.IsChainArc L₁ u v ↔ Scheduling.IsChainArc L₂ u v) :
    ∀ i : ℕ, (hi : i < L₁.length) → ∃ (hi2 : i < L₂.length), L₁[i] = L₂[i] := by
  intro i; induction i with
  | zero =>
    intro hi
    cases L₁ with
    | nil => simp at hi
    | cons a _ =>
      have hcons := (harc _ _).mp (Scheduling.isChainArc_sourceNode_cons_iff.mpr rfl)
      cases L₂ with
      | nil =>
        exact (Scheduling.sinkNode_ne_inr a (Scheduling.isChainArc_nil_iff.mp hcons).2.symm).elim
      | cons b _ =>
        exact ⟨by simp, Sum.inr.inj (Scheduling.isChainArc_sourceNode_cons_iff.mp hcons)⟩
  | succ k ih =>
    intro hk1
    obtain ⟨_, heqk⟩ := ih (by omega)
    have harc2 :=
      (harc _ _).mp (Scheduling.isChainArc_inr_inr_iff_getElem.mpr ⟨k, hk1, rfl, rfl⟩)
    rw [heqk] at harc2
    obtain ⟨j, hj, hj0, hj1⟩ := Scheduling.isChainArc_inr_inr_iff_getElem.mp harc2
    have hjk : j = k := (List.Nodup.getElem_inj_iff h2).mp hj0
    subst hjk; exact ⟨hj, hj1.symm⟩

private lemma nodup_chain_eq_of_yOfChain_eq {J : Type*} {L₁ L₂ : List J}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup)
    (heq : Scheduling.yOfChain L₁ = Scheduling.yOfChain L₂) : L₁ = L₂ := by
  have harc : ∀ u v : Bool ⊕ J, Scheduling.IsChainArc L₁ u v ↔ Scheduling.IsChainArc L₂ u v :=
    fun u v ↦ by
      have h := congrFun (congrFun heq u) v
      rw [← Scheduling.yOfChain_eq_one_iff, ← Scheduling.yOfChain_eq_one_iff, h]
  have h12 := nodup_chain_prefix_of_isChainArc h2 harc
  have h21 := nodup_chain_prefix_of_isChainArc h1 fun u v ↦ (harc u v).symm
  have hlen : L₁.length = L₂.length := by
    refine le_antisymm ?_ ?_
    · by_cases hne : L₁.length = 0
      · omega
      · obtain ⟨hi2, _⟩ := h12 (L₁.length - 1) (by omega); omega
    · by_cases hne : L₂.length = 0
      · omega
      · obtain ⟨hi1, _⟩ := h21 (L₂.length - 1) (by omega); omega
  exact List.ext_getElem hlen fun i hi1 _ ↦ (h12 i hi1).2

private lemma chainRel_of_isChainArc_inr {α : Type*} (R : α → α → Prop) :
    ∀ (L : List α), (∀ a b : α, Scheduling.IsChainArc L (Sum.inr a) (Sum.inr b) → R a b) →
      ChainRel R L
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    rw [chainRel_cons_cons]
    refine ⟨h a b (Scheduling.isChainArc_inr_inr_iff.mpr ⟨[], rest, rfl⟩),
      chainRel_of_isChainArc_inr R (b :: rest) fun x y hxy ↦ ?_⟩
    obtain ⟨l₁, l₂, hl⟩ := Scheduling.isChainArc_inr_inr_iff.mp hxy
    exact h x y (Scheduling.isChainArc_inr_inr_iff.mpr ⟨a :: l₁, l₂, by simp [hl]⟩)

private lemma isChainArc_inr_of_chainRel {α : Type*} {R : α → α → Prop} :
    ∀ {L : List α}, ChainRel R L →
      ∀ a b : α, Scheduling.IsChainArc L (Sum.inr a) (Sum.inr b) → R a b
  | [], _, a, b, h => by
    exfalso
    exact Scheduling.inr_ne_sourceNode a (Scheduling.isChainArc_nil_iff.mp h).1
  | [x], _, a, b, h => by
    exfalso
    obtain ⟨i, hi, _, _⟩ := Scheduling.isChainArc_inr_inr_iff_getElem.mp h
    simp at hi
  | x :: y :: rest, hrel, a, b, h => by
    rw [chainRel_cons_cons] at hrel
    obtain ⟨l₁, l₂, hl⟩ := Scheduling.isChainArc_inr_inr_iff.mp h
    cases l₁ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hl
      rw [← hl.1, ← hl.2.1]
      exact hrel.1
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at hl
      exact isChainArc_inr_of_chainRel hrel.2 a b
        (Scheduling.isChainArc_inr_inr_iff.mpr ⟨zs, l₂, hl.2⟩)

private lemma eq_of_sum_pair_le_one {T : Type*} [Fintype T] {g : T → ℝ}
    (hnn : ∀ r, 0 ≤ g r) (hle : ∑ r : T, g r ≤ 1) {r₁ r₂ : T}
    (h1 : g r₁ = 1) (h2 : g r₂ = 1) : r₁ = r₂ := by
  classical
  by_contra hne
  have hsub : ({r₁, r₂} : Finset T) ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hnn r
  rw [Finset.sum_pair hne, h1, h2] at hsum
  linarith

/-- Forward chain extraction theorem: any feasible solution to the Appendix A tail MIP satisfying
positive turnaround separation and connection-arc airport/authorization validity induces unique
duplicate-free tail chains `sched.tailSeq r` forming a `RecoverySchedule` satisfying
`TailNoOverlap`, `MaintenanceFixed`, `TailLocationConsistent`, `AircraftAuthorized`, and matching
the MIP cost `tailMipObjective`. -/
theorem tailMip_extract_chains_and_tail_feasibility
    [Fintype F] [Fintype T] [Fintype M] [Fintype P]
    {inst : RecoveryInstance F T C M P}
    {arcs : (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → Prop}
    {bigM : ℝ} {tConn : F → F → ℕ → ℝ}
    {x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ}
    {y : (F ⊕ M) → ℝ} {d : F → ℝ} {z : P → ℝ}
    (hFeas : IsTailMipFeasible inst arcs bigM tConn x y d z)
    (hArcCont : ∀ u v : F ⊕ M, arcs (Sum.inr u) (Sum.inr v) → taskDest inst u = taskOrig inst v)
    (hBoundEmpty : ∀ r : T, x r Scheduling.sourceNode Scheduling.sinkNode = 1 →
      (inst.tail r).initStartAirport = (inst.tail r).initEndAirport)
    (hBoundStart : ∀ (r : T) (u : F ⊕ M), x r Scheduling.sourceNode (Sum.inr u) = 1 →
      taskOrig inst u = (inst.tail r).initStartAirport)
    (hBoundEnd : ∀ (r : T) (u : F ⊕ M), x r (Sum.inr u) Scheduling.sinkNode = 1 →
      taskDest inst u = (inst.tail r).initEndAirport)
    (hAuth : ∀ (r : T) (u : Bool ⊕ (F ⊕ M)) (f : F),
      x r u (Sum.inr (Sum.inl f)) = 1 →
        (inst.flight f).orig ∈ (inst.tail r).authorizedAirports ∧
          (inst.flight f).dest ∈ (inst.tail r).authorizedAirports)
    (hPosSep : ∀ (r : T) (u : F ⊕ M),
      0 < (tailTaskEnd inst d u - tailTaskStart inst d u) + inst.tailTurnMin (inst.tail r).subtype)
    (hTurnFF : ∀ (r : T) (f f' : F),
      inst.tailTurnMin (inst.tail r).subtype ≤ tConn f f' (inst.tail r).subtype)
    (hMaintSep : ∀ (r : T) (u v : F ⊕ M), (u.isRight ∨ v.isRight) →
      x r (Sum.inr u) (Sum.inr v) = 1 →
        tailTaskEnd inst d u + inst.tailTurnMin (inst.tail r).subtype ≤ tailTaskStart inst d v) :
    ∃ (sched : RecoverySchedule F T C M P),
      (∀ r : T, (sched.tailSeq r).Nodup ∧
        x r = Scheduling.yOfChain (sched.tailSeq r) ∧
        (∀ L' : List (F ⊕ M), L'.Nodup → x r = Scheduling.yOfChain L' → L' = sched.tailSeq r)) ∧
      (∀ r : T,
        (∀ f : F, Sum.inl f ∈ sched.tailSeq r ↔
          sched.cancelled f = false ∧ sched.tailOf f = some r) ∧
        (∀ m : M, Sum.inr m ∈ sched.tailSeq r ↔ (inst.maint m).tail = r)) ∧
      TailNoOverlap inst sched ∧
      MaintenanceFixed inst sched ∧
      TailLocationConsistent inst sched ∧
      AircraftAuthorized inst sched ∧
      (∀ f, sched.cancelInd f = y (Sum.inl f) ∧ sched.delay f = d f ∧
        (∀ r, sched.tailInd r f = ∑ u : Bool ⊕ (F ⊕ M), x r u (Sum.inr (Sum.inl f)))) ∧
      (∀ p, sched.brokenInd p = z p) ∧
      totalCost inst sched = tailMipObjective inst x y d z := by
  classical
  rcases isTailMipFeasible_iff.mp hFeas with ⟨hFlow, hAssign, hMaint, hTurn, hPax⟩
  rcases isTailMipFlow_iff.mp hFlow with ⟨hxbin, hArcSupp, hPure⟩
  have hPairSep : ∀ (r : T) (u v : F ⊕ M),
      x r (Sum.inr u) (Sum.inr v) = 1 →
        tailTaskEnd inst d u + inst.tailTurnMin (inst.tail r).subtype ≤
          tailTaskStart inst d v := by
    intro r u v huv
    cases u with
    | inl f =>
      cases v with
      | inl f' =>
        have hsum_le : ∑ r' : T, ∑ w : Bool ⊕ (F ⊕ M), x r' w (Sum.inr (Sum.inl f')) ≤ 1 := by
          have hy_nn : 0 ≤ y (Sum.inl f') := ((isTailMipFlightAssign_iff.mp hAssign).1 f').nonneg
          linarith [(isTailMipFlightAssign_iff.mp hAssign).2 f']
        let S := Finset.univ.filter (fun r' : T ↦ (inst.tail r').subtype = (inst.tail r).subtype)
        have hsub_le : ∑ r' ∈ S, x r' (Sum.inr (Sum.inl f)) (Sum.inr (Sum.inl f')) ≤ 1 :=
          (Finset.sum_le_univ_sum_of_nonneg fun r' ↦ (hxbin r' _ _).nonneg).trans
            ((Finset.sum_le_sum fun r' _ ↦
              Finset.single_le_sum (fun w _ ↦ (hxbin r' w _).nonneg) (Finset.mem_univ _)).trans
              hsum_le)
        have hone_le : 1 ≤ ∑ r' ∈ S, x r' (Sum.inr (Sum.inl f)) (Sum.inr (Sum.inl f')) :=
          huv ▸ Finset.single_le_sum (fun r' _ ↦ (hxbin r' _ _).nonneg) (by simp [S])
        have hgap := tailMipTurnaroundBigM_exact_on_active hTurn (hArcSupp r _ _ (by linarith))
          (le_antisymm hsub_le hone_le)
        simp only [tailTaskEnd_inl, tailTaskStart_inl]
        linarith [hTurnFF r f f']
      | inr m => exact hMaintSep r (Sum.inl f) (Sum.inr m) (Or.inr rfl) huv
    | inr m => exact hMaintSep r (Sum.inr m) v (Or.inl rfl) huv
  have hchain : ∀ r : T, ∃ L : List (F ⊕ M), L.Nodup ∧
      (∀ u : F ⊕ M, u ∈ L ↔ Scheduling.outFlow (x r) u = 1) ∧
      (∀ u v : Bool ⊕ (F ⊕ M), x r u v = Scheduling.yOfChain L u v) := fun r ↦
    let δr : (F ⊕ M) → (F ⊕ M) → ℝ := fun u _ ↦
      (tailTaskEnd inst d u - tailTaskStart inst d u) + inst.tailTurnMin (inst.tail r).subtype
    have ⟨L, hnd, hmem, hy, _⟩ :=
      (Scheduling.isPureArcFlow_iff_isImmediateFlow_outFlow.mp (hPure r)).exists_chain
        (t := tailTaskStart inst d) (δ := δr) (hxbin r) (fun u _ _ ↦ hPosSep r u)
        (fun u v _ huv ↦ by
          have hp := hPairSep r u v huv
          have hδ : δr u v =
              (tailTaskEnd inst d u - tailTaskStart inst d u) +
                inst.tailTurnMin (inst.tail r).subtype := rfl
          linarith)
    ⟨L, hnd, hmem, hy⟩
  choose L hLnodup hLmem hLy using hchain
  have hxSumEq : ∀ (r : T) (u : F ⊕ M),
      ∑ w : Bool ⊕ (F ⊕ M), x r w (Sum.inr u) = Scheduling.outFlow (x r) u := fun r u ↦
    (Scheduling.isPureArcFlow_iff_isImmediateFlow_outFlow.mp (hPure r)).sum_in_task u
  have hOutBin : ∀ (r : T) (u : F ⊕ M), Optimization.IsBinary (Scheduling.outFlow (x r) u) := by
    intro r u
    by_cases hu : u ∈ L r
    · rw [(hLmem r u).mp hu]; exact Optimization.isBinary_one
    · have h0 : Scheduling.outFlow (x r) u = 0 := by
        rw [Scheduling.outFlow_apply]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [hLy r (Sum.inr u) v, Scheduling.yOfChain_eq_zero_iff]
        exact fun harc ↦ hu (Scheduling.mem_chainNodes_inr.mp harc.mem_left)
      rw [h0]; exact Optimization.isBinary_zero
  let tailOpt : F → Option T := fun f ↦
    if h : ∃ r : T, Sum.inl f ∈ L r then some h.choose else none
  let sched : RecoverySchedule F T C M P :=
    { cancelled := fun f ↦ decide (y (Sum.inl f) = 1), delay := d, tailOf := tailOpt,
      crewOf := fun _ ↦ ∅, brokenConn := fun p ↦ decide (z p = 1), tailSeq := L,
      crewDuties := fun _ ↦ [] }
  have hFlightUniq : ∀ (f : F) (r₁ r₂ : T),
      Sum.inl f ∈ L r₁ → Sum.inl f ∈ L r₂ → r₁ = r₂ := by
    intro f r₁ r₂ h1 h2
    have hsumT : ∑ r : T, ∑ w : Bool ⊕ (F ⊕ M), x r w (Sum.inr (Sum.inl f)) ≤ 1 := by
      have hy_nn : 0 ≤ y (Sum.inl f) := ((isTailMipFlightAssign_iff.mp hAssign).1 f).nonneg
      linarith [(isTailMipFlightAssign_iff.mp hAssign).2 f]
    exact eq_of_sum_pair_le_one
      (fun r ↦ Finset.sum_nonneg fun w _ ↦ (hxbin r w _).nonneg) hsumT
      (by rw [hxSumEq r₁ (Sum.inl f), (hLmem r₁ (Sum.inl f)).mp h1])
      (by rw [hxSumEq r₂ (Sum.inl f), (hLmem r₂ (Sum.inl f)).mp h2])
  have hRouteF : ∀ (r : T) (f : F),
      Sum.inl f ∈ L r ↔ sched.cancelled f = false ∧ sched.tailOf f = some r := by
    intro r f
    have hybin := (isTailMipFlightAssign_iff.mp hAssign).1 f
    constructor
    · intro hmem
      have hge1 : 1 ≤ ∑ r' : T, ∑ w : Bool ⊕ (F ⊕ M), x r' w (Sum.inr (Sum.inl f)) := by
        rw [← (hLmem r (Sum.inl f)).mp hmem, ← hxSumEq r (Sum.inl f)]
        exact Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun w _ ↦ (hxbin r' w _).nonneg)
          (Finset.mem_univ r)
      have hy0 : y (Sum.inl f) = 0 :=
        hybin.eq_zero_of_ne_one fun hy1 ↦ by linarith [(isTailMipFlightAssign_iff.mp hAssign).2 f]
      refine ⟨by simp [sched, hy0], ?_⟩
      simp only [sched, tailOpt]; split_ifs with hex
      · exact congrArg some (hFlightUniq f hex.choose r hex.choose_spec hmem)
      · exact absurd ⟨r, hmem⟩ hex
    · rintro ⟨_, htail⟩
      simp only [sched, tailOpt] at htail
      split_ifs at htail with hex
      · rw [← Option.some.inj htail]; exact hex.choose_spec
  have hRouteM : ∀ (r : T) (m : M), Sum.inr m ∈ L r ↔ (inst.maint m).tail = r := by
    intro r m
    have hym0 := (isTailMipMaintenance_iff.mp hMaint).1 m
    have hm1 := (isTailMipMaintenance_iff.mp hMaint).2.1 m
    have hm2 := (isTailMipMaintenance_iff.mp hMaint).2.2 m
    rw [hym0, zero_add] at hm1
    constructor
    · intro hmem
      symm
      exact eq_of_sum_pair_le_one
        (fun r' ↦ Finset.sum_nonneg fun w _ ↦ (hxbin r' w _).nonneg) hm1.le
        (by rw [hxSumEq r (Sum.inr m), (hLmem r (Sum.inr m)).mp hmem]) hm2
    · intro heq; subst heq
      rw [hLmem (inst.maint m).tail (Sum.inr m), ← hxSumEq (inst.maint m).tail (Sum.inr m)]
      exact hm2
  have hTailNoOverlap : TailNoOverlap inst sched := by
    rw [tailNoOverlap_def]
    intro r
    refine chainRel_of_isChainArc_inr _ (L r) fun u v harc ↦ ?_
    have hsep := hPairSep r u v (by
      rw [hLy r (Sum.inr u) (Sum.inr v), Scheduling.yOfChain_eq_one_iff.mpr harc])
    cases u <;> cases v <;>
      simpa [tailTaskEnd_inl, tailTaskEnd_inr, tailTaskStart_inl, tailTaskStart_inr,
        taskEffEnd_inl, taskEffEnd_inr, taskEffStart_inl, taskEffStart_inr,
        RecoverySchedule.effArr_apply, RecoverySchedule.effDep_apply, sched] using hsep
  have hMaintFixed : MaintenanceFixed inst sched := by
    rw [maintenanceFixed_def]
    exact fun m ↦ ⟨(hRouteM (inst.maint m).tail m).mpr rfl,
      fun r hr hmem ↦ hr ((hRouteM r m).mp hmem).symm⟩
  have hLoc : TailLocationConsistent inst sched := by
    rw [tailLocationConsistent_def]
    intro r
    refine ⟨chainRel_of_isChainArc_inr _ (L r) fun u v harc ↦ ?_, ?_⟩
    · have hx1 : x r (Sum.inr u) (Sum.inr v) = 1 := by
        rw [hLy r (Sum.inr u) (Sum.inr v), Scheduling.yOfChain_eq_one_iff.mpr harc]
      exact hArcCont u v (hArcSupp r _ _ (by linarith))
    · dsimp only [sched]
      cases hLr : L r with
      | nil =>
        have harc : Scheduling.IsChainArc (L r) Scheduling.sourceNode Scheduling.sinkNode := by
          rw [hLr]; exact Scheduling.isChainArc_nil_iff.mpr ⟨rfl, rfl⟩
        have hx1 : x r Scheduling.sourceNode Scheduling.sinkNode = 1 := by
          rw [hLy r Scheduling.sourceNode Scheduling.sinkNode,
            Scheduling.yOfChain_eq_one_iff.mpr harc]
        exact hBoundEmpty r hx1
      | cons a as =>
        have harc1 : Scheduling.IsChainArc (L r) Scheduling.sourceNode (Sum.inr a) := by
          rw [hLr]; exact Scheduling.isChainArc_sourceNode_cons_iff.mpr rfl
        have hx1 : x r Scheduling.sourceNode (Sum.inr a) = 1 := by
          rw [hLy r Scheduling.sourceNode (Sum.inr a),
            Scheduling.yOfChain_eq_one_iff.mpr harc1]
        have hne : L r ≠ [] := by simp [hLr]
        have harc2 : Scheduling.IsChainArc (L r)
            (Sum.inr ((a :: as).getLast (List.cons_ne_nil _ _))) Scheduling.sinkNode := by
          have hsnk := (Scheduling.isChainArc_sinkNode_iff_of_ne_nil hne).mpr rfl
          have hlast : (L r).getLast hne = (a :: as).getLast (List.cons_ne_nil _ _) := by
            simp [List.getLast_eq_getElem, hLr]
          rwa [← hlast]
        have hx2 : x r (Sum.inr ((a :: as).getLast (List.cons_ne_nil _ _)))
            Scheduling.sinkNode = 1 := by
          rw [hLy r _ Scheduling.sinkNode, Scheduling.yOfChain_eq_one_iff.mpr harc2]
        exact ⟨hBoundStart r a hx1, hBoundEnd r _ hx2⟩
  have hAuthorized : AircraftAuthorized inst sched := by
    rw [aircraftAuthorized_def]
    intro f r hr
    have hmem : Sum.inl f ∈ L r := by
      simp only [sched, tailOpt] at hr
      split_ifs at hr with hex
      rw [← Option.some.inj hr]
      exact hex.choose_spec
    have hsum1 : ∑ w : Bool ⊕ (F ⊕ M), x r w (Sum.inr (Sum.inl f)) = 1 := by
      rw [hxSumEq r (Sum.inl f), (hLmem r (Sum.inl f)).mp hmem]
    obtain ⟨w, _, hw1, _⟩ := (Scheduling.sum_binary_eq_one_iff Finset.univ
      (fun w _ ↦ hxbin r w _)).mp hsum1
    exact hAuth r w f hw1
  have hIndF : ∀ f, sched.cancelInd f = y (Sum.inl f) ∧ sched.delay f = d f ∧
      (∀ r, sched.tailInd r f = ∑ u : Bool ⊕ (F ⊕ M), x r u (Sum.inr (Sum.inl f))) := by
    intro f
    have hybin := (isTailMipFlightAssign_iff.mp hAssign).1 f
    refine ⟨?_, rfl, fun r ↦ ?_⟩
    · rw [RecoverySchedule.cancelInd_apply]
      rcases hybin with hy0 | hy1
      · simp [sched, hy0]
      · simp [sched, hy1]
    · by_cases hmem : Sum.inl f ∈ L r
      · have ht : sched.tailOf f = some r := ((hRouteF r f).mp hmem).2
        rw [RecoverySchedule.tailInd_of_eq ht, hxSumEq r (Sum.inl f), (hLmem r (Sum.inl f)).mp hmem]
      · have hne : sched.tailOf f ≠ some r := by
          intro htail
          have hcan : sched.cancelled f = false := by
            simp only [sched, tailOpt] at htail
            split_ifs at htail with hex
            have hsum1 : ∑ w, x hex.choose w (Sum.inr (Sum.inl f)) = 1 := by
              rw [hxSumEq _ (Sum.inl f), (hLmem _ (Sum.inl f)).mp hex.choose_spec]
            have hsumT : 1 ≤ ∑ r' : T, ∑ w, x r' w (Sum.inr (Sum.inl f)) := by
              calc (1 : ℝ) = ∑ w, x hex.choose w (Sum.inr (Sum.inl f)) := hsum1.symm
                _ ≤ ∑ r' : T, ∑ w, x r' w (Sum.inr (Sum.inl f)) :=
                  Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun w _ ↦
                    (hxbin r' w _).nonneg) (Finset.mem_univ _)
            have hy0 : y (Sum.inl f) = 0 := by
              rcases hybin with hy0 | hy1
              · exact hy0
              · linarith [(isTailMipFlightAssign_iff.mp hAssign).2 f]
            simp [sched, hy0]
          exact hmem ((hRouteF r f).mpr ⟨hcan, htail⟩)
        rw [RecoverySchedule.tailInd_of_ne hne, hxSumEq r (Sum.inl f)]
        exact ((hOutBin r (Sum.inl f)).eq_zero_of_ne_one fun h1 ↦
          hmem ((hLmem r (Sum.inl f)).mpr h1)).symm
  have hIndP : ∀ p, sched.brokenInd p = z p := by
    intro p
    have hzbin := (isTailMipPaxBigM_iff.mp hPax).1 p
    rw [RecoverySchedule.brokenInd_apply]
    rcases hzbin with hz0 | hz1
    · simp [sched, hz0]
    · simp [sched, hz1]
  have hCostEq : totalCost inst sched = tailMipObjective inst x y d z :=
    (tailMipObjective_eq_totalCost inst sched (fun r f ↦ (hIndF f).2.2 r |>.symm)
      (fun f ↦ (hIndF f).1.symm) (fun f ↦ (hIndF f).2.1.symm)
      (fun p ↦ (hIndP p).symm)).symm
  refine ⟨sched, fun r ↦ ⟨hLnodup r, funext fun u ↦ funext fun v ↦ hLy r u v,
    fun L' hnd' heq' ↦ ?_⟩, fun r ↦ ⟨hRouteF r, hRouteM r⟩,
    hTailNoOverlap, hMaintFixed, hLoc, hAuthorized, hIndF, hIndP, hCostEq⟩
  exact nodup_chain_eq_of_yOfChain_eq hnd' (hLnodup r)
    (heq'.symm.trans (funext fun u ↦ funext fun v ↦ hLy r u v))

/-- Converse theorem: any tail-only feasible `RecoverySchedule` induces via `Scheduling.chainToFlow`
a feasible point of the Appendix A tail MIP matching `totalCost inst sched`. -/
theorem tailMipFeasible_of_tailSchedule
    [Fintype F] [Fintype T] [Fintype M] [Fintype P]
    (inst : RecoveryInstance F T C M P)
    (arcs : (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → Prop)
    (bigM : ℝ) (tConn : F → F → ℕ → ℝ)
    (sched : RecoverySchedule F T C M P)
    (hArcs : ∀ r u v, Scheduling.IsChainArc (sched.tailSeq r) u v → arcs u v)
    (hRouteTail : ∀ r : T, (sched.tailSeq r).Nodup ∧
      (∀ f : F, Sum.inl f ∈ sched.tailSeq r ↔ sched.cancelled f = false ∧ sched.tailOf f = some r) ∧
      (∀ m : M, Sum.inr m ∈ sched.tailSeq r ↔ (inst.maint m).tail = r))
    (hTailNoOverlap : TailNoOverlap inst sched)
    (hMaint : MaintenanceFixed inst sched)
    (hAssign : CompleteAssignment inst sched)
    (hPax : PaxConnConsistent inst sched)
    (hdMax : inst.dMax ≤ 180)
    (hTurnConn : ∀ (f f' : F) (r : T),
      tConn f f' (inst.tail r).subtype ≤ inst.tailTurnMin (inst.tail r).subtype)
    (hBigMTurn : ∀ (f f' : F) (s : ℕ),
      tConn f f' s - ((inst.flight f').dep - ((inst.flight f).arr + 180)) ≤ bigM)
    (hBigMPax : ∀ p : P,
      (inst.pax p).minConnTime -
        ((inst.flight (inst.pax p).second).dep - ((inst.flight (inst.pax p).first).arr + 180)) ≤
        bigM) :
    let x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ :=
      fun r ↦ (Scheduling.chainToFlow (sched.tailSeq r)).2
    let y : (F ⊕ M) → ℝ := fun v ↦ match v with
      | Sum.inl f => sched.cancelInd f
      | Sum.inr _ => 0
    let d : F → ℝ := sched.delay
    let z : P → ℝ := sched.brokenInd
    IsTailMipFeasible inst arcs bigM tConn x y d z ∧
      tailMipObjective inst x y d z = totalCost inst sched := by
  classical
  dsimp only
  let x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ :=
    fun r ↦ (Scheduling.chainToFlow (sched.tailSeq r)).2
  let y : (F ⊕ M) → ℝ := fun v ↦ match v with
    | Sum.inl f => sched.cancelInd f
    | Sum.inr _ => 0
  let d : F → ℝ := sched.delay
  let z : P → ℝ := sched.brokenInd
  have hxEq : ∀ r u v, x r u v = Scheduling.yOfChain (sched.tailSeq r) u v := fun r u v ↦ by
    simp only [x, Scheduling.chainToFlow_snd]
  have hxBin : ∀ r u v, Optimization.IsBinary (x r u v) := fun r u v ↦ by
    rw [hxEq]; exact Scheduling.isBinary_yOfChain _ u v
  have hxImm : ∀ r : T, Scheduling.IsImmediateFlow (Scheduling.xOfChain (sched.tailSeq r)) (x r) :=
    fun r ↦ by
      simpa only [x, Scheduling.chainToFlow_snd] using
        Scheduling.isImmediateFlow_xOfChain_yOfChain (hRouteTail r).1
  have hxSumIn : ∀ (r : T) (a : F ⊕ M),
      ∑ u : Bool ⊕ (F ⊕ M), x r u (Sum.inr a) = Scheduling.xOfChain (sched.tailSeq r) a :=
    fun r a ↦ (hxImm r).sum_in_task a
  have hFlow : IsTailMipFlow arcs x := by
    refine ⟨hxBin, fun r u v hne ↦ hArcs r u v ?_, fun r ↦ (hxImm r).isPureArcFlow⟩
    rw [← Scheduling.yOfChain_eq_one_iff, ← hxEq]
    exact (hxBin r u v).eq_one_of_ne_zero hne
  have hDelayBounds : ∀ f : F, 0 ≤ d f ∧ d f ≤ 180 := by
    intro f
    rcases (completeAssignment_def inst sched).mp hAssign f with ⟨hcT, hcF⟩
    by_cases hcf : sched.cancelled f = true
    · dsimp only [d]; rw [(hcT hcf).2.2]; norm_num
    · obtain ⟨_, _, hd0, hdmax⟩ := hcF (Bool.eq_false_iff.mpr hcf)
      exact ⟨hd0, hdmax.trans hdMax⟩
  have hFlightAssign : IsTailMipFlightAssign x y := by
    refine ⟨fun f ↦ by
      simp only [y, RecoverySchedule.cancelInd_apply]; exact Optimization.isBinary_ite _,
      fun f ↦ ?_⟩
    rcases (completeAssignment_def inst sched).mp hAssign f with ⟨_, hcF⟩
    by_cases hcf : sched.cancelled f = true
    · have hzero : ∀ r : T, ∑ u : Bool ⊕ (F ⊕ M), x r u (Sum.inr (Sum.inl f)) = 0 := fun r ↦ by
        rw [hxSumIn, Scheduling.xOfChain_eq_zero_iff, (hRouteTail r).2.1 f]
        intro ⟨hf, _⟩; rw [hcf] at hf; cases hf
      simp [y, RecoverySchedule.cancelInd_apply, hcf, hzero]
    · have hcf' := Bool.eq_false_iff.mpr hcf
      obtain ⟨r₀, hr₀⟩ := (hcF hcf').1
      have huniq : ∀ r : T,
          ∑ u : Bool ⊕ (F ⊕ M), x r u (Sum.inr (Sum.inl f)) = if r = r₀ then 1 else 0 := by
        intro r; rw [hxSumIn]; split_ifs with hrr₀
        · subst hrr₀; rw [Scheduling.xOfChain_eq_one_iff, (hRouteTail r).2.1 f]; exact ⟨hcf', hr₀⟩
        · rw [Scheduling.xOfChain_eq_zero_iff, (hRouteTail r).2.1 f]
          exact fun ⟨_, hs⟩ ↦ hrr₀ (Option.some.inj (hs.symm.trans hr₀))
      simp [y, RecoverySchedule.cancelInd_apply, hcf', huniq]
  have hMaintMip : IsTailMipMaintenance inst x y := by
    refine ⟨fun _ ↦ rfl, fun m ↦ ?_, fun m ↦ ?_⟩
    · have huniq : ∀ r : T, ∑ u : Bool ⊕ (F ⊕ M), x r u (Sum.inr (Sum.inr m)) =
          if r = (inst.maint m).tail then 1 else 0 := by
        intro r; rw [hxSumIn]; split_ifs with hrm
        · subst hrm; rw [Scheduling.xOfChain_eq_one_iff]
          exact ((maintenanceFixed_def inst sched).mp hMaint m).1
        · rw [Scheduling.xOfChain_eq_zero_iff]
          exact ((maintenanceFixed_def inst sched).mp hMaint m).2 r hrm
      simp [y, huniq]
    · rw [hxSumIn, Scheduling.xOfChain_eq_one_iff]
      exact ((maintenanceFixed_def inst sched).mp hMaint m).1
  have hTurnBigM : IsTailMipTurnaroundBigM inst arcs bigM tConn x d := by
    refine ⟨hDelayBounds, fun f f' _ s ↦ ?_⟩
    have hsum_bin : Optimization.IsBinary
        (∑ r ∈ Finset.univ.filter (fun r : T ↦ (inst.tail r).subtype = s),
          x r (Sum.inr (Sum.inl f)) (Sum.inr (Sum.inl f'))) := by
      refine Scheduling.isBinary_sum_of_le_one _ (fun r _ ↦ hxBin r _ _) ?_
      have hfl := hFlightAssign.2 f'
      have hy_nn : 0 ≤ y (Sum.inl f') := (hFlightAssign.1 f').nonneg
      calc ∑ r ∈ Finset.univ.filter (fun r : T ↦ (inst.tail r).subtype = s),
              x r (Sum.inr (Sum.inl f)) (Sum.inr (Sum.inl f'))
          ≤ ∑ r : T, x r (Sum.inr (Sum.inl f)) (Sum.inr (Sum.inl f')) :=
            Finset.sum_le_univ_sum_of_nonneg fun r ↦ (hxBin r _ _).nonneg
        _ ≤ ∑ r : T, ∑ u : Bool ⊕ (F ⊕ M), x r u (Sum.inr (Sum.inl f')) :=
            Finset.sum_le_sum fun r _ ↦
              Finset.single_le_sum (fun u _ ↦ (hxBin r u _).nonneg) (Finset.mem_univ _)
        _ ≤ 1 := by linarith
    rcases hsum_bin with h0 | h1
    · exact tailMipTurnaroundBigM_vacuous_of_ge hDelayBounds h0 (hBigMTurn f f' s)
    · obtain ⟨r, hrMem, hr1, _⟩ := (Scheduling.sum_binary_eq_one_iff _
        (fun r _ ↦ hxBin r _ _)).mp h1
      have hrs : (inst.tail r).subtype = s := (Finset.mem_filter.mp hrMem).2
      rw [hxEq, Scheduling.yOfChain_eq_one_iff] at hr1
      have hrel := isChainArc_inr_of_chainRel ((tailNoOverlap_def inst sched).mp hTailNoOverlap r)
        (Sum.inl f) (Sum.inl f') hr1
      simp only [taskEffEnd_inl, taskEffStart_inl, RecoverySchedule.effArr_apply,
        RecoverySchedule.effDep_apply, hrs] at hrel
      rw [h1, sub_self, mul_zero, sub_zero]
      have ht := hTurnConn f f' r; rw [hrs] at ht; dsimp only [d]; linarith
  have hPaxBigM : IsTailMipPaxBigM inst bigM y d z := by
    refine ⟨fun p ↦ by
      simp only [z, RecoverySchedule.brokenInd_apply]
      exact Optimization.isBinary_ite _, fun p ↦ ?_⟩
    dsimp only
    have hpax := (paxConnConsistent_def inst sched).mp hPax p
    dsimp only at hpax
    by_cases hbp : sched.brokenConn p = true
    · have hzp : z p = 1 := (RecoverySchedule.brokenInd_eq_one_iff sched p).mpr hbp
      have hy1_le : y (Sum.inl (inst.pax p).first) ≤ 1 := by
        simp only [y, RecoverySchedule.cancelInd_apply]; split_ifs <;> norm_num
      have hy2_le : y (Sum.inl (inst.pax p).second) ≤ 1 := by
        simp only [y, RecoverySchedule.cancelInd_apply]; split_ifs <;> norm_num
      have hd1 := hDelayBounds (inst.pax p).first
      have hd2 := hDelayBounds (inst.pax p).second
      have hbp_m := hBigMPax p
      refine ⟨?_, by linarith, by linarith⟩
      rw [hzp, mul_one]; dsimp only [d]; linarith
    · have hbp' := Bool.eq_false_iff.mpr hbp
      have hzp : z p = 0 := (RecoverySchedule.brokenInd_eq_zero_iff sched p).mpr hbp'
      have hnot : ¬ (sched.cancelled (inst.pax p).first = true ∨
          sched.cancelled (inst.pax p).second = true ∨
          sched.effDep inst (inst.pax p).second - sched.effArr inst (inst.pax p).first <
            (inst.pax p).minConnTime) := fun h ↦ by rw [hpax.mpr h] at hbp'; cases hbp'
      push Not at hnot
      obtain ⟨hc1, hc2, hslk⟩ := hnot
      have hy1 : y (Sum.inl (inst.pax p).first) = 0 := by
        simp [y, RecoverySchedule.cancelInd_apply, Bool.eq_false_iff.mpr hc1]
      have hy2 : y (Sum.inl (inst.pax p).second) = 0 := by
        simp [y, RecoverySchedule.cancelInd_apply, Bool.eq_false_iff.mpr hc2]
      simp only [RecoverySchedule.effDep_apply, RecoverySchedule.effArr_apply] at hslk
      rw [hzp, hy1, hy2, mul_zero, sub_zero]
      exact ⟨hslk, le_rfl, le_rfl⟩
  have hTailIndEq : ∀ r f,
      ∑ u : Bool ⊕ (F ⊕ M), x r u (Sum.inr (Sum.inl f)) = sched.tailInd r f := by
    intro r f; rw [hxSumIn]
    by_cases hcf : sched.cancelled f = true
    · have hnot : Sum.inl f ∉ sched.tailSeq r := by
        rw [(hRouteTail r).2.1 f]; intro ⟨hf, _⟩; rw [hcf] at hf; cases hf
      have hnone := ((completeAssignment_def inst sched).mp hAssign f).1 hcf |>.1
      rw [Scheduling.xOfChain_eq_zero_iff.mpr hnot,
        RecoverySchedule.tailInd_of_ne (by simp [hnone])]
    · have hcf' := Bool.eq_false_iff.mpr hcf
      by_cases htail : sched.tailOf f = some r
      · rw [Scheduling.xOfChain_eq_one_iff.mpr (((hRouteTail r).2.1 f).mpr ⟨hcf', htail⟩),
          RecoverySchedule.tailInd_of_eq htail]
      · have hnot : Sum.inl f ∉ sched.tailSeq r := by
          rw [(hRouteTail r).2.1 f]; intro ⟨_, h⟩; exact htail h
        rw [Scheduling.xOfChain_eq_zero_iff.mpr hnot, RecoverySchedule.tailInd_of_ne htail]
  exact ⟨isTailMipFeasible_iff.mpr ⟨hFlow, hFlightAssign, hMaintMip, hTurnBigM, hPaxBigM⟩,
    tailMipObjective_eq_totalCost inst sched hTailIndEq (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

/-- Converse specialization to the canonical connection network `tailMipConnectionArcs inst`, where
`TailLocationConsistent` and `AircraftAuthorized` supply all chain-arc memberships. -/
theorem tailMipFeasible_connectionArcs_of_tailSchedule
    [Fintype F] [Fintype T] [Fintype M] [Fintype P]
    (inst : RecoveryInstance F T C M P)
    (bigM : ℝ) (tConn : F → F → ℕ → ℝ)
    (sched : RecoverySchedule F T C M P)
    (hRouteTail : ∀ r : T, (sched.tailSeq r).Nodup ∧
      (∀ f : F, Sum.inl f ∈ sched.tailSeq r ↔
        sched.cancelled f = false ∧ sched.tailOf f = some r) ∧
      (∀ m : M, Sum.inr m ∈ sched.tailSeq r ↔ (inst.maint m).tail = r))
    (hTailNoOverlap : TailNoOverlap inst sched)
    (hMaint : MaintenanceFixed inst sched)
    (hAssign : CompleteAssignment inst sched)
    (hLoc : TailLocationConsistent inst sched)
    (hAuth : AircraftAuthorized inst sched)
    (hPax : PaxConnConsistent inst sched)
    (hdMax : inst.dMax ≤ 180)
    (hTurnConn : ∀ (f f' : F) (r : T),
      tConn f f' (inst.tail r).subtype ≤ inst.tailTurnMin (inst.tail r).subtype)
    (hBigMTurn : ∀ (f f' : F) (s : ℕ),
      tConn f f' s - ((inst.flight f').dep - ((inst.flight f).arr + 180)) ≤ bigM)
    (hBigMPax : ∀ p : P,
      (inst.pax p).minConnTime -
        ((inst.flight (inst.pax p).second).dep - ((inst.flight (inst.pax p).first).arr + 180)) ≤
        bigM) :
    let x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ :=
      fun r ↦ (Scheduling.chainToFlow (sched.tailSeq r)).2
    let y : (F ⊕ M) → ℝ := fun v ↦ match v with
      | Sum.inl f => sched.cancelInd f
      | Sum.inr _ => 0
    let d : F → ℝ := sched.delay
    let z : P → ℝ := sched.brokenInd
    IsTailMipFeasible inst (tailMipConnectionArcs inst) bigM tConn x y d z ∧
      tailMipObjective inst x y d z = totalCost inst sched := by
  refine tailMipFeasible_of_tailSchedule inst (tailMipConnectionArcs inst) bigM tConn sched ?_
    hRouteTail hTailNoOverlap hMaint hAssign hPax hdMax hTurnConn hBigMTurn hBigMPax
  have hTaskAuth : ∀ (r : T) (a : F ⊕ M),
      a ∈ sched.tailSeq r → tailTaskAuthorized inst r a := by
    intro r a ha
    cases a with
    | inl f =>
      exact (tailTaskAuthorized_inl inst r f).mpr
        ((aircraftAuthorized_def inst sched).mp hAuth f r (((hRouteTail r).2.1 f).mp ha).2)
    | inr m => exact (tailTaskAuthorized_inr inst r m).mpr (((hRouteTail r).2.2 m).mp ha)
  intro r u v harc
  obtain ⟨hChainLoc, hBound⟩ := (tailLocationConsistent_def inst sched).mp hLoc r
  rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨a, rfl⟩
  · rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr v with rfl | rfl | ⟨b, rfl⟩
    · exact (Scheduling.not_isChainArc_self (hRouteTail r).1 Scheduling.sourceNode harc).elim
    · cases hLr : sched.tailSeq r with
      | nil => rw [hLr] at hBound; exact ⟨r, hBound⟩
      | cons a _ =>
        exfalso; rw [hLr] at harc
        exact Scheduling.sinkNode_ne_inr a (Scheduling.isChainArc_sourceNode_cons_iff.mp harc)
    · cases hLr : sched.tailSeq r with
      | nil =>
        exfalso; rw [hLr] at harc
        exact Scheduling.sinkNode_ne_inr b (Scheduling.isChainArc_nil_iff.mp harc).2.symm
      | cons a _ =>
        rw [hLr] at harc hBound
        have hab := Sum.inr.inj (Scheduling.isChainArc_sourceNode_cons_iff.mp harc)
        subst hab; refine ⟨r, hBound.1, hTaskAuth r b (by rw [hLr]; simp)⟩
  · exact (Scheduling.not_isChainArc_sinkNode_left (sched.tailSeq r) v harc).elim
  · rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr v with rfl | rfl | ⟨b, rfl⟩
    · exact (Scheduling.not_isChainArc_sourceNode_right (sched.tailSeq r) (Sum.inr a) harc).elim
    · cases hLr : sched.tailSeq r with
      | nil =>
        exfalso; rw [hLr] at harc
        exact Scheduling.inr_ne_sourceNode a (Scheduling.isChainArc_nil_iff.mp harc).1
      | cons c cs =>
        have hne : sched.tailSeq r ≠ [] := by simp [hLr]
        have hlast := Sum.inr.inj ((Scheduling.isChainArc_sinkNode_iff_of_ne_nil hne).mp harc)
        rw [hLr] at hBound
        have hlast' : a = (c :: cs).getLast (List.cons_ne_nil _ _) := by
          simpa [List.getLast_eq_getElem, hLr] using hlast
        subst hlast'
        refine ⟨r, hBound.2, hTaskAuth r _ (by rw [hLr]; exact List.getLast_mem _)⟩
    · rw [tailMipConnectionArcs_inr_inr]
      exact isChainArc_inr_of_chainRel hChainLoc a b harc

/-- Concrete intended-domain non-vacuity check: the 8-flight, 2-tail KLM Figure 1 schedule
induces a feasible point of the Appendix A tail MIP on `tailMipConnectionArcs klmFigure1Instance`
with objective value `8000`. -/
theorem klmFigure1Schedule_isTailMipFeasible :
    let x : Fin 2 → (Bool ⊕ (Fin 8 ⊕ Fin 0)) → (Bool ⊕ (Fin 8 ⊕ Fin 0)) → ℝ :=
      fun r ↦ (Scheduling.chainToFlow (klmFigure1Schedule.tailSeq r)).2
    let y : (Fin 8 ⊕ Fin 0) → ℝ := fun v ↦ match v with
      | Sum.inl f => klmFigure1Schedule.cancelInd f
      | Sum.inr _ => 0
    let d : Fin 8 → ℝ := klmFigure1Schedule.delay
    let z : Fin 1 → ℝ := klmFigure1Schedule.brokenInd
    IsTailMipFeasible klmFigure1Instance (tailMipConnectionArcs klmFigure1Instance) 1100
      (fun _ _ s ↦ klmFigure1Instance.tailTurnMin s) x y d z ∧
      tailMipObjective klmFigure1Instance x y d z = 8000 := by
  have hfeas := (isFeasibleSchedule_def klmFigure1Instance klmFigure1Schedule).mp
    klmFigure1Schedule_isFeasible
  have hres := tailMipFeasible_connectionArcs_of_tailSchedule klmFigure1Instance 1100
    (fun _ _ s ↦ klmFigure1Instance.tailTurnMin s) klmFigure1Schedule
    ((routeConsistent_def _ _).mp hfeas.1).1 ((noOverlap_iff _ _).mp hfeas.2.1).1
    hfeas.2.2.2.2.2.1 hfeas.2.2.2.2.2.2.1 ((locationConsistent_iff _ _).mp hfeas.2.2.2.2.2.2.2.1).1
    hfeas.2.2.2.2.1 hfeas.2.2.2.2.2.2.2.2 (by simp) (fun _ _ _ ↦ le_rfl)
    (fun f f' _ ↦ by fin_cases f <;> fin_cases f' <;> simp <;> norm_num)
    (fun p ↦ by simp; norm_num)
  exact ⟨hres.1, hres.2.trans klmFigure1Schedule_totalCost.1⟩

end ChainEquivalence

end Papers.arxiv_2505_04274
