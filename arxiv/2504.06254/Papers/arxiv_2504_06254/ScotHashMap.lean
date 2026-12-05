module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Amit Hasan Arovi, Ruslan Nikolaev,
   "Fixing Non-blocking Data Structures for Better Compatibility with Memory Reclamation
   Schemes", arXiv:2504.06254, https://arxiv.org/abs/2504.06254, DOI:
   https://doi.org/10.1145/3774934.3786455. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Locality
public import Papers.arxiv_2504_06254.ScotHarrisSafety
public import Papers.arxiv_2504_06254.ScotHarrisLinearizability
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# SCOT Extension: Lock-Free Hash Map

Formalizes the SCOT lock-free hash map from `arXiv:2504.06254` (§4.4, `main.tex:422-423`; §5.2,
`main.tex:448-449`): an array of independent SCOT-protected Harris linked-list buckets indexed by
`Idx` with hash function `hash : K → Idx`, sharing only **4 hazard pointers per thread** globally
across all buckets.

## Main definitions

* `Papers.arxiv_2504_06254.indexedProtectedFinset`: finite set of `(idx, addr)` pairs pinned by
  a shared 4-HP table together with each thread's active component (bucket or skip-list level).
* `Papers.arxiv_2504_06254.HashMapState`, `Papers.arxiv_2504_06254.hashMapInit`,
  `Papers.arxiv_2504_06254.projBucket`, `Papers.arxiv_2504_06254.HashMapLabel`,
  `Papers.arxiv_2504_06254.scotHashMapLTS`, `Papers.arxiv_2504_06254.HashMapDerefAddrs`,
  `Papers.arxiv_2504_06254.bucketSeqSpec`: concurrent SCOT hash map operational semantics and
  per-bucket sequential specification.

## Main results

* `Papers.arxiv_2504_06254.card_indexedProtectedFinset_le`: at most `4 * Fintype.card P`
  component-node pairs are pinned globally, independent of `Idx`.
* `Papers.arxiv_2504_06254.scotHashMap_proj_canReach`: every reachable hash-map state projects on
  each bucket `b` to a reachable `scotLTS` state.
* `Papers.arxiv_2504_06254.scotHashMap_memory_safe`: every dereference in every reachable state
  of `scotHashMapLTS` targets a `.live` or `.retired` slot.
* `Papers.arxiv_2504_06254.scotHashMap_bounded_limbo`: across all buckets simultaneously, at most
  `4 * Fintype.card P` retired nodes are pinned by hazard pointers.
* `Papers.arxiv_2504_06254.scotHashMap_isLinearizable`,
  `Papers.arxiv_2504_06254.scotHashMap_isSequentiallyConsistent`: multi-bucket linearizability
  and sequential consistency via Herlihy–Wing Theorem 1 (Locality, `isLinearizable_iff_forall_obj`).
* `Papers.arxiv_2504_06254.scotHashMap_nonvacuity`: concrete multi-bucket reachable witness with
  reclamation (`.freed`) in bucket `0` and concurrent traversal in bucket `1`.
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib Cslib.Distributed.ConcurrentObjects

universe u v

/-! ### Shared Bounded-Limbo Bound for Indexed 4-HP Structures -/

/-- Set of `(idx, addr)` node locations pinned by some thread `p`'s shared 4-HP table while `p` is
operating on component `idx` (a hash-map bucket or skip-list level). -/
@[expose]
def indexedProtectedFinset {Idx : Type v} {P : Type u} [DecidableEq Idx]
    [Fintype P] (active : P → Option Idx) (hp : HpTable P 4) : Finset (Idx × ℕ) :=
  (Finset.univ (α := P) ×ˢ Finset.univ (α := Fin 4)).biUnion fun pi =>
    match active pi.1, hp pi.1 pi.2 with
    | some idx, some a => {(idx, a)}
    | _, _ => ∅

/-- Membership characterization of `indexedProtectedFinset`. -/
theorem mem_indexedProtectedFinset {Idx : Type v} {P : Type u} [DecidableEq Idx]
    [Fintype P] (active : P → Option Idx) (hp : HpTable P 4) (b : Idx) (a : ℕ) :
    (b, a) ∈ indexedProtectedFinset active hp ↔
      ∃ (p : P) (i : Fin 4), active p = some b ∧ hp p i = some a := by
  simp only [indexedProtectedFinset, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists]
  constructor
  · rintro ⟨p, i, hmem⟩
    cases ha : active p with
    | none => simp [ha] at hmem
    | some b' =>
      cases hh : hp p i with
      | none => simp [ha, hh] at hmem
      | some a' =>
        simp only [ha, hh, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact ⟨p, i, ha, hh⟩
  · rintro ⟨p, i, ha, hh⟩
    exact ⟨p, i, by simp [ha, hh]⟩

/-- At most `4 * Fintype.card P` component-node pairs are pinned globally across all components,
independent of the cardinality of `Idx`. -/
theorem card_indexedProtectedFinset_le {Idx : Type v} {P : Type u} [DecidableEq Idx]
    [Fintype P] (active : P → Option Idx) (hp : HpTable P 4) :
    (indexedProtectedFinset active hp).card ≤ 4 * Fintype.card P := by
  calc
    (indexedProtectedFinset active hp).card
      ≤ ∑ pi ∈ (Finset.univ (α := P) ×ˢ Finset.univ (α := Fin 4)),
          (match active pi.1, hp pi.1 pi.2 with
           | some idx, some a => ({(idx, a)} : Finset (Idx × ℕ))
           | _, _ => ∅).card := by
        unfold indexedProtectedFinset; exact Finset.card_biUnion_le
    _ ≤ ∑ _pi ∈ (Finset.univ (α := P) ×ˢ Finset.univ (α := Fin 4)), 1 := by
        refine Finset.sum_le_sum fun pi _ => ?_
        cases active pi.1 <;> cases hp pi.1 pi.2 <;> simp
    _ = 4 * Fintype.card P := by
        simp [Fintype.card_fin, Nat.mul_comm]

/-! ### Framing Lemma for `scotStep` -/

private theorem finishDoFind_frame {P K : Type u} [DecidableEq P] [LinearOrder K]
    (s : ScotState P K) (p : P) (op : OpKind K) (prev : ℕ) (curr : Option ℕ)
    (nextPtr : MarkedPtr) :
    (∀ q, q ≠ p →
      (finishDoFind s p op prev curr nextPtr).hp q = s.hp q ∧
      (finishDoFind s p op prev curr nextPtr).threads q = s.threads q) ∧
    (finishDoFind s p op prev curr nextPtr).history = s.history := by
  cases op with
  | search k =>
    rw [finishDoFind_search]
    refine ⟨fun q hqp => ⟨?_, ?_⟩, rfl⟩
    · funext i; simp [hqp]
    · simp [Function.update_of_ne hqp]
  | insert k newNode =>
    rw [finishDoFind_insert]
    split_ifs
    · refine ⟨fun q hqp => ⟨?_, ?_⟩, rfl⟩
      · funext i; simp [hqp]
      · simp [Function.update_of_ne hqp]
    · exact ⟨fun q hqp => ⟨rfl, Function.update_of_ne hqp _ _⟩, rfl⟩
  | delete k =>
    cases curr with
    | none =>
      rw [finishDoFind_delete_none]
      refine ⟨fun q hqp => ⟨?_, ?_⟩, rfl⟩
      · funext i; simp [hqp]
      · simp [Function.update_of_ne hqp]
    | some c =>
      rw [finishDoFind_delete_some]
      split_ifs
      · exact ⟨fun q hqp => ⟨rfl, Function.update_of_ne hqp _ _⟩, rfl⟩
      · refine ⟨fun q hqp => ⟨?_, ?_⟩, rfl⟩
        · funext i; simp [hqp]
        · simp [Function.update_of_ne hqp]

/-- Framing characterization of `scotStep s p`: threads `q ≠ p` keep their hazard pointers and
control phase unchanged; `.returning r` clears `hp p`, sets `threads p := .idle`, appends
`.resp p () r`, and sets `completed = true`; all other phases leave `history` unchanged and return
`completed = false`. -/
theorem scotStep_frame {P K : Type u} [DecidableEq P] [LinearOrder K]
    (s : ScotState P K) (p : P) :
    (∀ q, q ≠ p →
      (scotStep s p).1.hp q = s.hp q ∧ (scotStep s p).1.threads q = s.threads q) ∧
    (∀ r, s.threads p = .returning r →
      (scotStep s p).2 = true ∧
      (scotStep s p).1.hp p = (fun _ => none) ∧
      (scotStep s p).1.threads p = .idle ∧
      (scotStep s p).1.history = s.history ++ [.resp p () r]) ∧
    ((∀ r, s.threads p ≠ .returning r) →
      (scotStep s p).2 = false ∧
      (scotStep s p).1.history = s.history) := by
  cases hth : s.threads p with
  | idle =>
    rw [scotStep_of_idle hth]
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
  | insertAlloc k =>
    rw [scotStep_of_insertAlloc hth]
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
  | findStart op =>
    rw [scotStep_of_findStart hth]
    exact ⟨fun q hqp => ⟨by funext i; simp [hqp],
      Function.update_of_ne hqp _ _⟩, (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
  | findAtHead op =>
    rw [scotStep_of_findAtHead hth]
    exact ⟨fun q hqp => ⟨by funext i; simp [hqp],
      Function.update_of_ne hqp _ _⟩, (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
  | findAtHeadVal op ptr =>
    rw [scotStep_of_findAtHeadVal hth]
    split_ifs
    · exact ⟨fun q hqp => ⟨rfl, Function.update_of_ne hqp _ _⟩,
        (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
    · cases ptr.addr <;>
        exact ⟨fun q hqp => ⟨by funext i; simp [hqp],
          Function.update_of_ne hqp _ _⟩, (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
  | findProtectRead op prev pn curr =>
    rw [scotStep_of_findProtectRead hth]
    exact ⟨fun q hqp => ⟨by funext i; simp [hqp],
      Function.update_of_ne hqp _ _⟩, (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
  | findProtectVal op prev pn curr ptr =>
    rw [scotStep_of_findProtectVal hth]
    split_ifs
    · exact ⟨fun q hqp => ⟨rfl, Function.update_of_ne hqp _ _⟩,
        (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨fun q hqp => ⟨rfl, Function.update_of_ne hqp _ _⟩,
        (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
    · cases ptr.addr <;>
        exact ⟨fun q hqp => ⟨by funext i; simp [hqp],
          Function.update_of_ne hqp _ _⟩, (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨fun q hqp => ⟨rfl, Function.update_of_ne hqp _ _⟩,
        (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
  | findScotCheck op prev pn curr ptr =>
    rw [scotStep_of_findScotCheck hth]
    split_ifs
    · exact ⟨fun q hqp => ⟨rfl, Function.update_of_ne hqp _ _⟩,
        (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
    · cases ptr.addr <;>
        exact ⟨fun q hqp => ⟨by funext i; simp [hqp],
          Function.update_of_ne hqp _ _⟩, (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
  | findAfterLoop op prev pn curr nextPtr =>
    rw [scotStep_of_findAfterLoop hth]
    split_ifs
    · cases pn with
      | none =>
        exact ⟨fun q hqp => ⟨rfl, Function.update_of_ne hqp _ _⟩,
          (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
      | some a =>
        dsimp only; split_ifs <;>
          exact ⟨fun q hqp => ⟨rfl, Function.update_of_ne hqp _ _⟩,
            (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
    · have hf := finishDoFind_frame s p op prev curr nextPtr
      exact ⟨hf.1, (fun _ h => nomatch h), fun _ => ⟨rfl, hf.2⟩⟩
  | findRetireLoop op prev curr nextPtr walk =>
    rw [scotStep_of_findRetireLoop hth]; dsimp only
    split_ifs
    · have hf := finishDoFind_frame
        { s with heap := Function.update s.heap walk (s.heap walk).retire }
        p op prev curr nextPtr
      exact ⟨hf.1, (fun _ h => nomatch h), fun _ => ⟨rfl, hf.2⟩⟩
    · cases (s.heap walk).nextOrNull.addr with
      | none =>
        have hf := finishDoFind_frame
          { s with heap := Function.update s.heap walk (s.heap walk).retire }
          p op prev curr nextPtr
        exact ⟨hf.1, (fun _ h => nomatch h), fun _ => ⟨rfl, hf.2⟩⟩
      | some w' =>
        exact ⟨fun q hqp => ⟨rfl, Function.update_of_ne hqp _ _⟩,
          (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
  | insertCAS k newNode prev curr =>
    rw [scotStep_of_insertCAS hth]
    split_ifs
    · exact ⟨fun q hqp => ⟨by funext i; simp [hqp], Function.update_of_ne hqp _ _⟩,
        (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨fun q hqp => ⟨rfl, Function.update_of_ne hqp _ _⟩,
        (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
  | deleteMark k prev curr nextPtr =>
    rw [scotStep_of_deleteMark hth]
    split_ifs <;>
      exact ⟨fun q hqp => ⟨rfl, Function.update_of_ne hqp _ _⟩,
        (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
  | deleteUnlink prev curr nextAddr =>
    rw [scotStep_of_deleteUnlink hth]
    split_ifs <;>
      exact ⟨fun q hqp => ⟨by funext i; simp [hqp], Function.update_of_ne hqp _ _⟩,
        (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
  | returning res =>
    rw [scotStep_of_returning hth]
    refine ⟨fun q hqp => ⟨by funext i; simp [hqp], Function.update_of_ne hqp _ _⟩,
      fun r hr => ?_, fun h => absurd rfl (h res)⟩
    injection hr with hr'; subst hr'
    exact ⟨rfl, by funext i; simp, Function.update_self p .idle s.threads, rfl⟩

/-! ### Event Retagging and Bucket Sequential Specification -/

/-- Key targeted by a `SetOp K` operation. -/
@[expose]
def SetOp.key {K : Type u} : SetOp K → K
  | .search k => k
  | .insert k => k
  | .delete k => k

/-- Retag a bucket-indexed event (`Obj = Idx`) to a single-object event (`Obj = Unit`) for
projecting a hash-map bucket history into `scotLTS`. -/
@[expose]
def eventToUnit {Idx P K : Type u} :
    Event P (fun _ : Idx => SetOp K) (fun _ : Idx => Bool) →
    Event P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool)
  | .inv p _ op => .inv p () op
  | .resp p _ res => .resp p () res

private def eventOfBucket {Idx P K : Type u} (b : Idx) :
    Event P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool) →
    Event P (fun _ : Idx => SetOp K) (fun _ : Idx => Bool)
  | .inv p _ op => .inv p b op
  | .resp p _ res => .resp p b res

private theorem eventOfBucket_proc {Idx P K : Type u} (b : Idx)
    (e : Event P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool)) :
    (eventOfBucket b e).proc = e.proc := by
  cases e <;> rfl

private theorem eventOfBucket_obj {Idx P K : Type u} (b : Idx)
    (e : Event P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool)) :
    (eventOfBucket b e).obj = b := by
  cases e <;> rfl

private theorem eventOfBucket_isResp {Idx P K : Type u} (b : Idx)
    (e : Event P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool)) :
    (eventOfBucket b e).isResp = e.isResp := by
  cases e <;> rfl

private theorem eventOfBucket_eventToUnit {Idx P K : Type u} {b : Idx}
    {e : Event P (fun _ : Idx => SetOp K) (fun _ : Idx => Bool)} (hobj : e.obj = b) :
    eventOfBucket b (eventToUnit e) = e := by
  cases e <;> cases hobj <;> rfl

private theorem procSubhistory_map_eventOfBucket {Idx P K : Type u} [DecidableEq P] (b : Idx)
    (L : History P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool)) (p : P) :
    History.procSubhistory (L.map (eventOfBucket b)) p =
      (History.procSubhistory L p).map (eventOfBucket b) := by
  simp only [History.procSubhistory, List.filter_map]
  congr 1
  exact List.filter_congr fun e _ => by simp only [Function.comp_def, eventOfBucket_proc]

private theorem complete_map_eventOfBucket {Idx P K : Type u} [DecidableEq P] (b : Idx)
    (L : History P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool)) :
    History.complete (L.map (eventOfBucket b)) = (History.complete L).map (eventOfBucket b) := by
  induction L with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | inv p u op =>
      simp only [List.map_cons, eventOfBucket, History.complete, List.any_map]
      have hany : (rest.any ((fun e' => decide (e'.proc = p)) ∘ eventOfBucket b)) =
          (rest.any fun e' => decide (e'.proc = p)) := by
        simp only [Function.comp_def, eventOfBucket_proc]
      rw [hany]
      cases rest.any fun e' => decide (e'.proc = p) <;> simp [ih, eventOfBucket]
    | resp p u res =>
      simp only [List.map_cons, eventOfBucket, History.complete, ih]

private theorem isSequential_map_eventOfBucket {Idx P K : Type u} (b : Idx) :
    ∀ {L : History P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool)},
      History.IsSequential L → History.IsSequential (L.map (eventOfBucket b))
  | [], _ => trivial
  | [.inv _ _ _], _ => trivial
  | [.resp _ _ _], h | .inv _ _ _ :: .inv _ _ _ :: _, h | .resp _ _ _ :: _ :: _, h =>
    False.elim h
  | .inv _ _ _ :: .resp _ _ _ :: _, h =>
    ⟨h.1, rfl, isSequential_map_eventOfBucket b h.2.2⟩

private theorem evalMachine_map_eventOfBucket {Idx P K : Type u} [DecidableEq K] (b : Idx) :
    ∀ {st : Finset K} {L : History P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool)},
      SeqSpec.evalMachine () setStep st L →
      SeqSpec.evalMachine b setStep st (L.map (eventOfBucket b))
  | _, [], _ => trivial
  | _, [.inv _ _ _], _ => rfl
  | _, [.resp _ _ _], h | _, .inv _ _ _ :: .inv _ _ _ :: _, h | _, .resp _ _ _ :: _ :: _, h =>
    False.elim h
  | _, .inv _ _ _ :: .resp _ _ _ :: _, h => by
    obtain ⟨_, _, hp, hres, hrest⟩ := h
    exact ⟨rfl, rfl, hp, hres, evalMachine_map_eventOfBucket b hrest⟩

private theorem nthFilterPos_map {α β : Type*} (f : α → β) (q : β → Bool) :
    ∀ (L : List α) (n : ℕ),
      List.nthFilterPos q (L.map f) n = List.nthFilterPos (fun a => q (f a)) L n
  | [], _ => rfl
  | a :: rest, 0 => by
    simp only [List.map_cons, List.nthFilterPos]
    by_cases h : q (f a) = true <;> simp [h, nthFilterPos_map f q rest 0]
  | a :: rest, n + 1 => by
    simp only [List.map_cons, List.nthFilterPos]
    by_cases h : q (f a) = true <;> simp [h, nthFilterPos_map f q rest]

private theorem nthProcPos_map_eventOfBucket {Idx P K : Type u} [DecidableEq P] (b : Idx)
    (p : P) (L : History P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool)) (n : ℕ) :
    History.nthProcPos p (L.map (eventOfBucket b)) n = History.nthProcPos p L n := by
  dsimp only [History.nthProcPos]
  rw [nthFilterPos_map]
  congr 1; funext e; rw [eventOfBucket_proc]

private theorem map_eventOfBucket_eventToUnit {Idx P K : Type u} {b : Idx}
    {H : History P (fun _ : Idx => SetOp K) (fun _ : Idx => Bool)}
    (hobj : ∀ e ∈ H, e.obj = b) :
    (H.map eventToUnit).map (eventOfBucket b) = H := by
  induction H with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, eventOfBucket_eventToUnit (hobj e List.mem_cons_self),
      ih (fun e' hm => hobj e' (List.mem_cons_of_mem e hm))]

/-- Per-bucket sequential ordered-set specification for bucket `b : Idx` of a concurrent hash map
(`Obj = Idx`, each bucket initialized to `∅ : Finset K`). -/
@[expose]
def bucketSeqSpec {Idx : Type u} (P K : Type u) [DecidableEq K] (b : Idx) :
    SeqSpec P (fun _ : Idx => SetOp K) (fun _ : Idx => Bool) b :=
  SeqSpec.ofMachine b (∅ : Finset K) setStep

private theorem isLinearizable_of_map_eventToUnit {Idx P K : Type u}
    [DecidableEq Idx] [DecidableEq P] [DecidableEq K] {b : Idx}
    {H : History P (fun _ : Idx => SetOp K) (fun _ : Idx => Bool)}
    (hobj : ∀ e ∈ H, e.obj = b)
    (hlin : IsLinearizable (fun _ : Unit => setSeqSpec P K) (H.map eventToUnit)) :
    IsLinearizable (bucketSeqSpec P K) H := by
  obtain ⟨H'_u, ⟨R_u, hresp_u, rfl, hwf_u⟩, S_u, hseq_u, hleg_u, heq_u, hprec_u⟩ := hlin
  let R := R_u.map (eventOfBucket b)
  let S := S_u.map (eventOfBucket b)
  have hH_rt : (H.map eventToUnit).map (eventOfBucket b) = H :=
    map_eventOfBucket_eventToUnit hobj
  have hH'_eq : (H.map eventToUnit ++ R_u).map (eventOfBucket b) = H ++ R := by
    rw [List.map_append, hH_rt]
  refine ⟨H ++ R, ⟨R, ?_, rfl, ?_⟩, S, isSequential_map_eventOfBucket b hseq_u, ?_, ?_, ?_⟩
  · intro e hm
    obtain ⟨eu, heu, rfl⟩ := List.mem_map.mp hm
    rw [eventOfBucket_isResp]
    exact hresp_u eu heu
  · intro p
    rw [← hH'_eq, procSubhistory_map_eventOfBucket]
    exact isSequential_map_eventOfBucket b (hwf_u p)
  · intro y
    by_cases hy : y = b
    · subst hy
      have hS_obj : ∀ e ∈ S, e.obj = y := by
        intro e hm; obtain ⟨eu, _, rfl⟩ := List.mem_map.mp hm; exact eventOfBucket_obj y eu
      rw [History.objSubhistory_eq_self_of_forall_obj hS_obj]
      have hlu := hleg_u ()
      rw [History.objSubhistory_eq_self_of_forall_obj fun _ _ => rfl] at hlu
      rw [mem_setSeqSpec_allowed, SeqSpec.mem_ofMachine_allowed] at hlu
      rw [bucketSeqSpec, SeqSpec.mem_ofMachine_allowed]
      exact evalMachine_map_eventOfBucket y hlu
    · have hS_ne : ∀ e ∈ S, e.obj ≠ y := by
        intro e hm; obtain ⟨eu, _, rfl⟩ := List.mem_map.mp hm
        rw [eventOfBucket_obj]; exact Ne.symm hy
      rw [History.objSubhistory_eq_nil_of_forall_ne hS_ne]
      exact (bucketSeqSpec P K y).nil_mem
  · intro p
    rw [← hH'_eq, complete_map_eventOfBucket, procSubhistory_map_eventOfBucket,
      procSubhistory_map_eventOfBucket, heq_u p]
  · intro e₀ e₁ hc₀ hc₁ hpr
    have hc₀_u : History.IsCompletedOp (H.map eventToUnit ++ R_u) e₀ := by
      dsimp only [History.IsCompletedOp, History.respPos] at hc₀ ⊢
      rwa [← hH'_eq, nthProcPos_map_eventOfBucket] at hc₀
    have hc₁_u : History.IsCompletedOp (H.map eventToUnit ++ R_u) e₁ := by
      dsimp only [History.IsCompletedOp, History.respPos] at hc₁ ⊢
      rwa [← hH'_eq, nthProcPos_map_eventOfBucket] at hc₁
    have hpr_u : History.prec (H.map eventToUnit) e₀ e₁ := by
      obtain ⟨r, i, hr, hi, hlt⟩ := hpr
      rw [← hH_rt] at hr hi
      dsimp only [History.respPos, History.invPos] at hr hi
      rw [nthProcPos_map_eventOfBucket] at hr hi
      exact ⟨r, i, hr, hi, hlt⟩
    obtain ⟨r, i, hr, hi, hlt⟩ := hprec_u e₀ e₁ hc₀_u hc₁_u hpr_u
    exact ⟨r, i, by dsimp only [History.respPos]; rw [nthProcPos_map_eventOfBucket]; exact hr,
      by dsimp only [History.invPos]; rw [nthProcPos_map_eventOfBucket]; exact hi, hlt⟩

/-! ### SCOT Lock-Free Hash Map State, LTS, Safety, and Locality-Based Linearizability -/

/-- Global configuration of a concurrent SCOT lock-free hash map (`main.tex:423, 448-449`) with
bucket index type `Idx`, thread type `P`, and key type `K`. Every thread owns only **4** hazard
pointers (`HpTable P 4`) shared across all buckets. -/
@[ext]
structure HashMapState (Idx P K : Type u) where
  /-- Per-bucket Harris linked-list heaps. -/
  heaps : Idx → (ℕ → HeapSlot K)
  /-- Global 4-HP table shared across all buckets (4 HPs per thread total). -/
  hp : HpTable P 4
  /-- Bucket currently being operated on by each thread (`none` when idle). -/
  activeBucket : P → Option Idx
  /-- Per-thread SCOT Harris control phase. -/
  threads : P → ScotPhase K
  /-- Global multi-bucket concurrent invocation/response history (`Obj = Idx`). -/
  history : History P (fun _ : Idx => SetOp K) (fun _ : Idx => Bool)

/-- Initial empty SCOT hash map configuration: every bucket holds an empty sentinel list, all
hazard pointers are cleared, all threads are idle, and the history is empty. -/
@[expose]
def hashMapInit (Idx P K : Type u) : HashMapState Idx P K where
  heaps := fun _ => (scotInit P K).heap
  hp := fun _ _ => none
  activeBucket := fun _ => none
  threads := fun _ => .idle
  history := []

/-- Project a global SCOT hash map configuration onto bucket `b : Idx`, yielding a single-list
`ScotState P K`. -/
@[expose]
def projBucket {Idx P K : Type u} [DecidableEq Idx]
    (s : HashMapState Idx P K) (b : Idx) : ScotState P K where
  heap := s.heaps b
  hp := fun p i => if s.activeBucket p = some b then s.hp p i else none
  threads := fun p => if s.activeBucket p = some b then s.threads p else .idle
  history := (History.objSubhistory s.history b).map eventToUnit

/-- History update for a hash-map `.step p` transition on bucket `b`: appends `.resp p b r` when
`ph = .returning r` and leaves `H` unchanged otherwise. -/
@[expose]
def hashMapStepHistory {Idx P K : Type u}
    (H : History P (fun _ : Idx => SetOp K) (fun _ : Idx => Bool)) (p : P) (b : Idx) :
    ScotPhase K → History P (fun _ : Idx => SetOp K) (fun _ : Idx => Bool)
  | .returning r => H ++ [.resp p b r]
  | _ => H

/-- Transition labels of the concurrent SCOT hash map LTS. -/
inductive HashMapLabel (Idx P K : Type u) where
  /-- Idle thread `p` invokes `op`, hashed into bucket `hash op.key`. -/
  | invoke (p : P) (op : SetOp K)
  /-- Thread `p` allocates node `addr` in its active bucket `b` (`unallocated` or `freed`). -/
  | alloc (p : P) (b : Idx) (addr : ℕ)
  /-- Active thread `p` performs one deterministic SCOT step on its active bucket. -/
  | step (p : P)
  /-- Adversarial SMR reclaims unprotected retired node `addr` in bucket `b`. -/
  | reclaim (b : Idx) (addr : ℕ)
  deriving @[expose] DecidableEq

/-- Full fine-grained concurrent `Cslib.LTS` for the SCOT lock-free hash map (`main.tex:423,
448-449`), parameterized by bucket index type `Idx`, thread type `P`, key type `K`, and hash
function `hash : K → Idx`. -/
@[expose]
def scotHashMapLTS (Idx P K : Type u) [DecidableEq Idx] [DecidableEq P] [LinearOrder K]
    (hash : K → Idx) : LTS (HashMapState Idx P K) (HashMapLabel Idx P K) where
  Tr s lbl s' :=
    match lbl with
    | .invoke p op =>
      s.activeBucket p = none ∧ s.threads p = .idle ∧
        let b := hash op.key
        let nextPh : ScotPhase K := match op with
          | .search k => .findStart (.search k)
          | .insert k => .insertAlloc k
          | .delete k => .findStart (.delete k)
        s' = { s with
          hp := clearHp s.hp p
          activeBucket := Function.update s.activeBucket p (some b)
          threads := Function.update s.threads p nextPh
          history := s.history ++ [.inv p b op] }
    | .alloc p b addr =>
      ∃ k, s.activeBucket p = some b ∧ s.threads p = .insertAlloc k ∧
        ((s.heaps b addr).status = .unallocated ∨ (s.heaps b addr).status = .freed) ∧
        s' = { s with
          heaps := Function.update s.heaps b
            (Function.update (s.heaps b) addr ((s.heaps b addr).alloc ⟨some k, MarkedPtr.null⟩))
          threads := Function.update s.threads p (.findStart (.insert k addr)) }
    | .step p =>
      ∃ b, s.activeBucket p = some b ∧ s.threads p ≠ .idle ∧ (∀ k, s.threads p ≠ .insertAlloc k) ∧
        let res := scotStep (projBucket s b) p
        s' = {
          heaps := Function.update s.heaps b res.1.heap
          hp := Function.update s.hp p (res.1.hp p)
          activeBucket := if res.2 then Function.update s.activeBucket p none else s.activeBucket
          threads := Function.update s.threads p (res.1.threads p)
          history := hashMapStepHistory s.history p b (s.threads p) }
    | .reclaim b addr =>
      (∃ nd, (s.heaps b addr).status = .retired nd) ∧
        (∀ p i, s.activeBucket p = some b → s.hp p i ≠ some addr) ∧
        s' = { s with
          heaps := Function.update s.heaps b
            (Function.update (s.heaps b) addr (s.heaps b addr).free) }

/-- Exact set of `(bucket, addr)` locations dereferenced by thread `p` in hash-map state `s`. -/
@[expose]
def HashMapDerefAddrs {Idx P K : Type u} [DecidableEq Idx]
    (s : HashMapState Idx P K) (p : P) : Set (Idx × ℕ) :=
  match s.activeBucket p with
  | none => ∅
  | some b => { ba | ba.1 = b ∧ ba.2 ∈ DerefAddrs (projBucket s b) p }

private theorem projBucket_step {Idx P K : Type u} [DecidableEq Idx] [DecidableEq P]
    [LinearOrder K] {hash : K → Idx} {s s' : HashMapState Idx P K} {lbl : HashMapLabel Idx P K}
    (htr : (scotHashMapLTS Idx P K hash).Tr s lbl s') (b : Idx) :
    projBucket s' b = projBucket s b ∨
      ∃ l : ScotLabel P K, (scotLTS P K).Tr (projBucket s b) l (projBucket s' b) := by
  cases lbl with
  | invoke p op =>
    rcases htr with ⟨hab, hth, rfl⟩
    by_cases hbb : b = hash op.key
    · subst hbb
      right
      refine ⟨.invoke p op, by simp [projBucket, hab], ?_⟩
      refine ScotState.ext rfl ?_ ?_ ?_
      · funext q i
        by_cases hqp : q = p
        · subst hqp; simp [projBucket, hab]
        · simp [projBucket, hqp]
      · funext q
        by_cases hqp : q = p
        · subst hqp; simp only [projBucket, Function.update_self, ↓reduceIte]; rfl
        · simp [projBucket, Function.update_of_ne hqp]
      · simp [projBucket, History.objSubhistory_append, History.objSubhistory_cons, eventToUnit]
    · left
      refine ScotState.ext rfl ?_ ?_ ?_
      · funext q i
        by_cases hqp : q = p
        · subst hqp; simp [projBucket, hab, Ne.symm hbb]
        · simp [projBucket, hqp]
      · funext q
        by_cases hqp : q = p
        · subst hqp; simp [projBucket, hab, Ne.symm hbb]
        · simp [projBucket, Function.update_of_ne hqp]
      · simp [projBucket, History.objSubhistory_append, History.objSubhistory_cons, Ne.symm hbb]
  | alloc p b₀ addr =>
    rcases htr with ⟨k, hab, hth, hfree, rfl⟩
    by_cases hbb : b = b₀
    · subst hbb
      right
      refine ⟨.alloc p addr, k, by simp [projBucket, hab, hth], hfree, ?_⟩
      refine ScotState.ext (by simp [projBucket]) rfl ?_ rfl
      funext q
      by_cases hqp : q = p
      · subst hqp; simp [projBucket, hab]
      · simp [projBucket, Function.update_of_ne hqp]
    · left
      refine ScotState.ext (by simp [projBucket, Function.update_of_ne hbb]) rfl ?_ rfl
      funext q
      by_cases hqp : q = p
      · subst hqp; simp [projBucket, hab, Ne.symm hbb]
      · simp [projBucket, Function.update_of_ne hqp]
  | step p =>
    rcases htr with ⟨b₀, hab, hne_idle, hne_alloc, rfl⟩
    obtain ⟨hfr_other, hfr_ret, hfr_nret⟩ := scotStep_frame (projBucket s b₀) p
    have hth_proj : (projBucket s b₀).threads p = s.threads p := by simp [projBucket, hab]
    by_cases hret : ∃ r, s.threads p = .returning r
    · obtain ⟨r, hthp⟩ := hret
      obtain ⟨hdone, hhp_p, hth_p, hhist⟩ := hfr_ret r (hth_proj.trans hthp)
      have hhist_eq : hashMapStepHistory s.history p b₀ (s.threads p) =
          s.history ++ [.resp p b₀ r] := by rw [hthp]; rfl
      by_cases hbb : b = b₀
      · subst hbb
        right
        refine ⟨.step p, by rw [hth_proj]; exact hne_idle, by rw [hth_proj]; exact hne_alloc, ?_⟩
        simp only [hdone, ↓reduceIte, hhist_eq]
        refine ScotState.ext ?_ ?_ ?_ ?_
        · simp only [projBucket, Function.update_self]
        · funext q i
          by_cases hqp : q = p
          · subst hqp
            have h0 : (scotStep (projBucket s b) q).1.hp q i = none := congrFun hhp_p i
            rw [h0]
            simp only [projBucket, Function.update_self, reduceCtorEq, ↓reduceIte]
          · have h0 : (scotStep (projBucket s b) p).1.hp q i = (projBucket s b).hp q i :=
              congrFun (hfr_other q hqp).1 i
            rw [h0]
            simp only [projBucket, Function.update_of_ne hqp]
        · funext q
          by_cases hqp : q = p
          · subst hqp
            rw [hth_p]
            simp only [projBucket, Function.update_self, reduceCtorEq, ↓reduceIte]
          · rw [(hfr_other q hqp).2]
            simp only [projBucket, Function.update_of_ne hqp]
        · rw [hhist]
          simp only [projBucket, History.objSubhistory_append, History.objSubhistory_cons,
            Event.obj_resp, ↓reduceIte, History.objSubhistory_nil, List.map_append, List.map_cons,
            List.map_nil, eventToUnit]
      · left
        simp only [hdone, ↓reduceIte, hhist_eq]
        refine ScotState.ext ?_ ?_ ?_ ?_
        · simp only [projBucket, Function.update_of_ne hbb]
        · funext q i
          by_cases hqp : q = p
          · subst hqp
            simp only [projBucket, Function.update_self, reduceCtorEq, ↓reduceIte, hab,
              Option.some.injEq, Ne.symm hbb]
          · simp only [projBucket, Function.update_of_ne hqp]
        · funext q
          by_cases hqp : q = p
          · subst hqp
            simp only [projBucket, Function.update_self, reduceCtorEq, ↓reduceIte, hab,
              Option.some.injEq, Ne.symm hbb]
          · simp only [projBucket, Function.update_of_ne hqp]
        · simp only [projBucket, History.objSubhistory_append, History.objSubhistory_cons,
            Event.obj_resp, Ne.symm hbb, ↓reduceIte, History.objSubhistory_nil, List.append_nil]
    · have hnr : ∀ r, s.threads p ≠ .returning r := fun r h => hret ⟨r, h⟩
      obtain ⟨hdone, hhist⟩ := hfr_nret (fun r h => hnr r (hth_proj.symm.trans h))
      have hhist_eq : hashMapStepHistory s.history p b₀ (s.threads p) = s.history := by
        cases h : s.threads p
        case returning r => exact absurd h (hnr r)
        all_goals rfl
      by_cases hbb : b = b₀
      · subst hbb
        right
        refine ⟨.step p, by rw [hth_proj]; exact hne_idle, by rw [hth_proj]; exact hne_alloc, ?_⟩
        simp only [hdone, Bool.false_eq_true, ↓reduceIte, hhist_eq]
        refine ScotState.ext ?_ ?_ ?_ ?_
        · simp only [projBucket, Function.update_self]
        · funext q i
          by_cases hqp : q = p
          · subst hqp
            simp only [projBucket, hab, ↓reduceIte, Function.update_self]
          · have h0 : (scotStep (projBucket s b) p).1.hp q i = (projBucket s b).hp q i :=
              congrFun (hfr_other q hqp).1 i
            rw [h0]
            simp only [projBucket, Function.update_of_ne hqp]
        · funext q
          by_cases hqp : q = p
          · subst hqp
            simp only [projBucket, hab, ↓reduceIte, Function.update_self]
          · rw [(hfr_other q hqp).2]
            simp only [projBucket, Function.update_of_ne hqp]
        · rw [hhist]; rfl
      · left
        simp only [hdone, Bool.false_eq_true, ↓reduceIte, hhist_eq]
        refine ScotState.ext ?_ ?_ ?_ rfl
        · simp only [projBucket, Function.update_of_ne hbb]
        · funext q i
          by_cases hqp : q = p
          · subst hqp
            simp only [projBucket, hab, Option.some.injEq, Ne.symm hbb, ↓reduceIte]
          · simp only [projBucket, Function.update_of_ne hqp]
        · funext q
          by_cases hqp : q = p
          · subst hqp
            simp only [projBucket, hab, Option.some.injEq, Ne.symm hbb, ↓reduceIte]
          · simp only [projBucket, Function.update_of_ne hqp]
  | reclaim b₀ addr =>
    rcases htr with ⟨hret, hunprot, rfl⟩
    by_cases hbb : b = b₀
    · subst hbb
      right
      refine ⟨.reclaim addr, hret, ?_, ?_⟩
      · rintro ⟨q, i, hq⟩
        dsimp only [projBucket] at hq
        split_ifs at hq with hqb
        exact hunprot q i hqb hq
      · exact ScotState.ext (by simp [projBucket]) rfl rfl rfl
    · left
      exact ScotState.ext (by simp [projBucket, Function.update_of_ne hbb]) rfl rfl rfl

/-- **Bucket-projection simulation**: every reachable state of `scotHashMapLTS` projects on every
bucket `b : Idx` to a reachable state of the single-list `scotLTS P K`. -/
theorem scotHashMap_proj_canReach {Idx P K : Type u} [DecidableEq Idx] [DecidableEq P]
    [LinearOrder K] {hash : K → Idx} {s : HashMapState Idx P K}
    (hreach : (scotHashMapLTS Idx P K hash).CanReach (hashMapInit Idx P K) s) (b : Idx) :
    (scotLTS P K).CanReach (scotInit P K) (projBucket s b) := by
  obtain ⟨μs, hmtr⟩ := hreach
  have hinit : projBucket (hashMapInit Idx P K) b = scotInit P K := by
    refine ScotState.ext rfl (by funext _ _; simp [projBucket, hashMapInit])
      (by funext _; simp [projBucket, hashMapInit]) rfl
  have hbase : (scotLTS P K).CanReach (scotInit P K) (projBucket (hashMapInit Idx P K) b) := by
    rw [hinit]; exact ⟨[], LTS.MTr.refl⟩
  have go : ∀ {s₁ s₂ : HashMapState Idx P K} {tr},
      (scotHashMapLTS Idx P K hash).MTr s₁ tr s₂ →
      (scotLTS P K).CanReach (scotInit P K) (projBucket s₁ b) →
      (scotLTS P K).CanReach (scotInit P K) (projBucket s₂ b) := by
    intro s₁ s₂ tr hm
    induction hm with
    | refl => exact id
    | stepL htr _ ih =>
      intro hinv
      apply ih
      rcases projBucket_step htr b with heq | ⟨l, hstep⟩
      · rw [heq]; exact hinv
      · obtain ⟨t, ht⟩ := hinv
        exact ⟨t ++ [l], LTS.MTr.stepR _ ht hstep⟩
  exact go hmtr hbase

/-- **SCOT memory safety for the lock-free hash map** (`main.tex:423, 448-449`):
In every reachable state of `scotHashMapLTS`, every `(bucket, addr)` dereferenced by any thread
targets a `.live` or `.retired` slot (`HeapSlot.IsLiveOrRetired`), never `.freed` or `.unallocated`,
under concurrent operations across all buckets, adversarial SMR reclamation, and ABA recycling. -/
theorem scotHashMap_memory_safe {Idx P K : Type u} [DecidableEq Idx] [DecidableEq P]
    [LinearOrder K] {hash : K → Idx} {s : HashMapState Idx P K}
    (hreach : (scotHashMapLTS Idx P K hash).CanReach (hashMapInit Idx P K) s)
    (p : P) {ba : Idx × ℕ} (hderef : ba ∈ HashMapDerefAddrs s p) :
    (s.heaps ba.1 ba.2).IsLiveOrRetired := by
  unfold HashMapDerefAddrs at hderef
  cases hab : s.activeBucket p with
  | none => rw [hab] at hderef; exact False.elim hderef
  | some b =>
    rw [hab] at hderef
    rcases hderef with ⟨hb, ha⟩
    rw [hb]
    exact scotHarris_memory_safe (scotHashMap_proj_canReach hreach b) p ha

/-- **SCOT bounded unreclaimed memory for the lock-free hash map** (`main.tex:423, 448-449`):
Across all buckets simultaneously (independent of the number of buckets `Idx`), at most
`4 * Fintype.card P` bucket-node pairs `(b, a)` are pinned by hazard pointers; every retired node
outside that finite set is immediately eligible for `.reclaim b a`. -/
theorem scotHashMap_bounded_limbo {Idx P K : Type u} [DecidableEq Idx] [DecidableEq P]
    [Fintype P] [LinearOrder K] (hash : K → Idx) (s : HashMapState Idx P K) :
    ∃ blocked : Finset (Idx × ℕ), blocked.card ≤ 4 * Fintype.card P ∧
      ∀ b a, (∃ nd, (s.heaps b a).status = .retired nd) → (b, a) ∉ blocked →
        ∃ s', (scotHashMapLTS Idx P K hash).Tr s (.reclaim b a) s' := by
  refine ⟨indexedProtectedFinset s.activeBucket s.hp,
    card_indexedProtectedFinset_le s.activeBucket s.hp, fun b a hret hnot => ?_⟩
  refine ⟨_, hret, ?_, rfl⟩
  intro p i hab hhp
  exact hnot ((mem_indexedProtectedFinset s.activeBucket s.hp b a).2 ⟨p, i, hab, hhp⟩)

private def HashMapHistWF {Idx P K : Type u} [DecidableEq P]
    (s : HashMapState Idx P K) : Prop :=
  ∀ p : P,
    match s.activeBucket p with
    | none =>
      ∃ cs : List (OpCall P (fun _ : Idx => SetOp K) (fun _ : Idx => Bool)),
        History.procSubhistory s.history p = cs.flatMap OpCall.toEvents
    | some b =>
      ∃ (cs : List (OpCall P (fun _ : Idx => SetOp K) (fun _ : Idx => Bool))) (op : SetOp K),
        History.procSubhistory s.history p = cs.flatMap OpCall.toEvents ++ [.inv p b op]

private theorem scotHashMap_histWF_reachable {Idx P K : Type u} [DecidableEq Idx] [DecidableEq P]
    [LinearOrder K] {hash : K → Idx} {s : HashMapState Idx P K}
    (hreach : (scotHashMapLTS Idx P K hash).CanReach (hashMapInit Idx P K) s) :
    HashMapHistWF s := by
  obtain ⟨μs, hmtr⟩ := hreach
  refine LTS.mtrInv_of_trInv (fun s₁ lbl s₂ htr hwf => ?_) (hashMapInit Idx P K) μs s hmtr
    (fun _ => ⟨[], rfl⟩)
  cases lbl with
  | invoke p op =>
    rcases htr with ⟨hab, _, rfl⟩
    intro q
    by_cases hqp : q = p
    · subst hqp
      have hq := hwf q
      rw [hab] at hq
      obtain ⟨cs, hcs⟩ := hq
      simp only [Function.update_self, History.procSubhistory_append, hcs,
        History.procSubhistory_cons, Event.proc_inv, ↓reduceIte, History.procSubhistory_nil]
      exact ⟨cs, op, rfl⟩
    · have hq := hwf q
      simp only [Function.update_of_ne hqp, History.procSubhistory_append,
        History.procSubhistory_cons, Event.proc_inv, Ne.symm hqp, ↓reduceIte,
        History.procSubhistory_nil, List.append_nil]
      exact hq
  | alloc p b addr =>
    rcases htr with ⟨_, _, _, _, rfl⟩
    exact hwf
  | step p =>
    rcases htr with ⟨b₀, hab, _, _, rfl⟩
    obtain ⟨_, hfr_ret, hfr_nret⟩ := scotStep_frame (projBucket s₁ b₀) p
    have hth_proj : (projBucket s₁ b₀).threads p = s₁.threads p := by simp [projBucket, hab]
    intro q
    by_cases hret : ∃ r, s₁.threads p = .returning r
    · obtain ⟨r, hthp⟩ := hret
      have hdone : (scotStep (projBucket s₁ b₀) p).2 = true := (hfr_ret r (hth_proj.trans hthp)).1
      have hhist_eq : hashMapStepHistory s₁.history p b₀ (s₁.threads p) =
          s₁.history ++ [.resp p b₀ r] := by rw [hthp]; rfl
      by_cases hqp : q = p
      · subst hqp
        have hq := hwf q
        rw [hab] at hq
        obtain ⟨cs, op, hcs⟩ := hq
        simp only [hdone, ↓reduceIte, Function.update_self, hhist_eq, History.procSubhistory_append,
          hcs, History.procSubhistory_cons, Event.proc_resp, History.procSubhistory_nil]
        refine ⟨cs ++ [⟨q, b₀, op, r⟩], ?_⟩
        simp [OpCall.toEvents]
      · have hq := hwf q
        simp only [hdone, ↓reduceIte, Function.update_of_ne hqp, hhist_eq,
          History.procSubhistory_append, History.procSubhistory_cons, Event.proc_resp, Ne.symm hqp,
          History.procSubhistory_nil, List.append_nil]
        exact hq
    · have hnr : ∀ r, s₁.threads p ≠ .returning r := fun r h => hret ⟨r, h⟩
      have hdone : (scotStep (projBucket s₁ b₀) p).2 = false :=
        (hfr_nret (fun r h => hnr r (hth_proj.symm.trans h))).1
      have hhist_eq : hashMapStepHistory s₁.history p b₀ (s₁.threads p) = s₁.history := by
        cases h : s₁.threads p
        case returning r => exact absurd h (hnr r)
        all_goals rfl
      simpa only [hdone, Bool.false_eq_true, ↓reduceIte, hhist_eq] using hwf q
  | reclaim b addr =>
    rcases htr with ⟨_, _, rfl⟩
    exact hwf

/-- **Multi-bucket linearizability of the SCOT lock-free hash map** (`main.tex:423, 448-449`):
For every reachable state `s` of `scotHashMapLTS`, the global multi-bucket concurrent history
`s.history` is linearizable with respect to `bucketSeqSpec P K`. Proved by composing single-bucket
linearizability (`scotHarris_isLinearizable`) via **Herlihy–Wing Theorem 1 (Locality)**
(`Cslib.Distributed.ConcurrentObjects.isLinearizable_iff_forall_obj`). -/
theorem scotHashMap_isLinearizable {Idx P K : Type u} [DecidableEq Idx] [DecidableEq P]
    [LinearOrder K] {hash : K → Idx} {s : HashMapState Idx P K}
    (hreach : (scotHashMapLTS Idx P K hash).CanReach (hashMapInit Idx P K) s) :
    IsLinearizable (bucketSeqSpec P K) s.history := by
  have hwf : History.WellFormed s.history := by
    intro p
    have h := scotHashMap_histWF_reachable hreach p
    cases hab : s.activeBucket p with
    | none =>
      rw [hab] at h; obtain ⟨cs, hcs⟩ := h
      rw [hcs]; exact History.isSequential_flatMap_toEvents cs
    | some b =>
      rw [hab] at h; obtain ⟨cs, op, hcs⟩ := h
      rw [hcs]; clear hcs
      induction cs with
      | nil => trivial
      | cons c rest ih => exact ⟨rfl, rfl, ih⟩
  refine (isLinearizable_iff_forall_obj (bucketSeqSpec P K) hwf).mpr fun b => ?_
  have hlin_b := scotHarris_isLinearizable (scotHashMap_proj_canReach hreach b)
  exact isLinearizable_of_map_eventToUnit
    (fun e hm => of_decide_eq_true (List.mem_filter.mp hm).2) hlin_b

/-- **Sequential consistency of the SCOT lock-free hash map** (corollary of
`scotHashMap_isLinearizable`). -/
theorem scotHashMap_isSequentiallyConsistent {Idx P K : Type u} [DecidableEq Idx] [DecidableEq P]
    [LinearOrder K] {hash : K → Idx} {s : HashMapState Idx P K}
    (hreach : (scotHashMapLTS Idx P K hash).CanReach (hashMapInit Idx P K) s) :
    IsSequentiallyConsistent (bucketSeqSpec P K) s.history :=
  (scotHashMap_isLinearizable hreach).isSequentiallyConsistent

/-! ### Non-Vacuity Witness (Multi-Bucket Hash Map) -/

private theorem hmStepReach {S L : Type u} {lts : LTS S L} {s₀ s₁ : S}
    (hreach : lts.CanReach s₀ s₁) (lbl : L) (s₂ : S) (hstep : lts.Tr s₁ lbl s₂) :
    lts.CanReach s₀ s₂ :=
  let ⟨tr, hmtr⟩ := hreach
  ⟨tr ++ [lbl], LTS.MTr.stepR _ hmtr hstep⟩

private def hmMkHeap (h0 h1 : HeapSlot ℕ) : ℕ → HeapSlot ℕ
  | 0 => h0
  | 1 => h1
  | _ => { status := .unallocated, ver := 0 }

private def hmMkFin2 {α : Type u} (v0 v1 : α) : Fin 2 → α
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1

private def hmMkHp4 (a0 a1 a2 a3 : Option ℕ) : Fin 4 → Option ℕ
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3

/-- Parity hash `k ↦ k mod 2` used in the 2-bucket non-vacuity witness `scotHashMap_nonvacuity`. -/
@[expose]
def mod2Hash (k : ℕ) : Fin 2 := ⟨k % 2, Nat.mod_lt k (by decide)⟩

private theorem hmEqFin2Heap {f g : Fin 2 → ℕ → HeapSlot ℕ}
    (h00 : f 0 0 = g 0 0) (h01 : f 0 1 = g 0 1) (h02 : ∀ n, f 0 (n + 2) = g 0 (n + 2))
    (h10 : f 1 0 = g 1 0) (h11 : f 1 1 = g 1 1) (h12 : ∀ n, f 1 (n + 2) = g 1 (n + 2)) :
    f = g := by
  funext b a
  fin_cases b
  · cases a with
    | zero => exact h00
    | succ n => cases n with | zero => exact h01 | succ m => exact h02 m
  · cases a with
    | zero => exact h10
    | succ n => cases n with | zero => exact h11 | succ m => exact h12 m

private theorem hmEqFin2Hp4 {f g : Fin 2 → Fin 4 → Option ℕ}
    (h : ∀ (p : Fin 2) (i : Fin 4), f p i = g p i) : f = g := by
  funext p i; exact h p i

/-- **Non-vacuity witness for `scotHashMapLTS`** (`Idx = Fin 2`, `P = Fin 2`, `K = ℕ`, `mod2Hash`):
there exists a reachable multi-bucket configuration where bucket `0` has a reclaimed `.freed` node
at address `1` (after `Insert(2)`, `Delete(2)`, and SMR reclamation), bucket `1` contains a live
node `3` at address `1`, thread `1` is actively dereferencing `(1, 1)` during `Search(3)`, and
`scotHashMap_memory_safe` and `scotHashMap_isLinearizable` hold jointly. -/
theorem scotHashMap_nonvacuity :
    ∃ s : HashMapState (Fin 2) (Fin 2) ℕ,
      (scotHashMapLTS (Fin 2) (Fin 2) ℕ mod2Hash).CanReach (hashMapInit (Fin 2) (Fin 2) ℕ) s ∧
      (s.heaps 0 1).status = .freed ∧
      (∃ nd, (s.heaps 1 1).status = .live nd ∧ nd.key = some 3) ∧
      ((1 : Fin 2), 1) ∈ HashMapDerefAddrs s 1 ∧
      IsLinearizable (bucketSeqSpec (Fin 2) ℕ) s.history := by
  let hd0 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.null⟩, ver := 0 }
  let hd1 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.unmarked (some 1)⟩, ver := 0 }
  let un0 : HeapSlot ℕ := { status := .unallocated, ver := 0 }
  let n2_a : HeapSlot ℕ := { status := .live ⟨some 2, MarkedPtr.null⟩, ver := 1 }
  let n2_m : HeapSlot ℕ := { status := .live ⟨some 2, MarkedPtr.mkMarked none⟩, ver := 1 }
  let n2_r : HeapSlot ℕ := { status := .retired ⟨some 2, MarkedPtr.mkMarked none⟩, ver := 1 }
  let n2_f : HeapSlot ℕ := { status := .freed, ver := 1 }
  let n3_a : HeapSlot ℕ := { status := .live ⟨some 3, MarkedPtr.null⟩, ver := 1 }
  let hpE := hmMkHp4 none none none none
  let empB := hmMkHeap hd0 un0
  let mkS (b0 b1 : ℕ → HeapSlot ℕ) (hp0_ hp1_ : Fin 4 → Option ℕ)
      (ab0 ab1 : Option (Fin 2)) (t0 t1 : ScotPhase ℕ)
      (H : History (Fin 2) (fun _ : Fin 2 => SetOp ℕ) (fun _ : Fin 2 => Bool)) :
      HashMapState (Fin 2) (Fin 2) ℕ :=
    ⟨hmMkFin2 b0 b1, hmMkFin2 hp0_ hp1_, hmMkFin2 ab0 ab1, hmMkFin2 t0 t1, H⟩
  have hmStep {s₁ : HashMapState (Fin 2) (Fin 2) ℕ} (s₂ : HashMapState (Fin 2) (Fin 2) ℕ)
      (b p : Fin 2)
      (hr : (scotHashMapLTS (Fin 2) (Fin 2) ℕ mod2Hash).CanReach (hashMapInit (Fin 2) (Fin 2) ℕ) s₁)
      (hab : s₁.activeBucket p = some b) (hni : s₁.threads p ≠ .idle)
      (hna : ∀ k, s₁.threads p ≠ .insertAlloc k)
      (h1 : s₂.heaps = Function.update s₁.heaps b (scotStep (projBucket s₁ b) p).1.heap)
      (h2 : s₂.hp = Function.update s₁.hp p ((scotStep (projBucket s₁ b) p).1.hp p))
      (h3 : s₂.activeBucket = if (scotStep (projBucket s₁ b) p).2 then
          Function.update s₁.activeBucket p none else s₁.activeBucket)
      (h4 : s₂.threads = Function.update s₁.threads p ((scotStep (projBucket s₁ b) p).1.threads p))
      (h5 : s₂.history = hashMapStepHistory s₁.history p b (s₁.threads p)) :
      (scotHashMapLTS (Fin 2) (Fin 2) ℕ mod2Hash).CanReach (hashMapInit (Fin 2) (Fin 2) ℕ) s₂ :=
    hmStepReach hr (.step p) s₂ ⟨b, hab, hni, hna, HashMapState.ext h1 h2 h3 h4 h5⟩
  have hInit : mkS empB empB hpE hpE none none .idle .idle [] = hashMapInit (Fin 2) (Fin 2) ℕ :=
    HashMapState.ext
      (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
      (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl)
      (funext fun p => by fin_cases p <;> rfl)
      (funext fun p => by fin_cases p <;> rfl) rfl
  have r0 : (scotHashMapLTS (Fin 2) (Fin 2) ℕ mod2Hash).CanReach
      (hashMapInit (Fin 2) (Fin 2) ℕ) (mkS empB empB hpE hpE none none .idle .idle []) :=
    hInit ▸ ⟨[], LTS.MTr.refl⟩
  -- Phase 1: thread 0 inserts `2` into bucket `0`, deletes `2`, and SMR reclaims `(0, 1)`.
  let H1 : History (Fin 2) (fun _ : Fin 2 => SetOp ℕ) (fun _ : Fin 2 => Bool) :=
    [.inv 0 0 (.insert 2)]
  let s1 := mkS empB empB hpE hpE (some 0) none (.insertAlloc 2) .idle H1
  have r1 := hmStepReach r0 (.invoke 0 (.insert 2)) s1 ⟨rfl, rfl, HashMapState.ext rfl
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl)
    (funext fun p => by fin_cases p <;> rfl) (funext fun p => by fin_cases p <;> rfl) rfl⟩
  let s2 := mkS (hmMkHeap hd0 n2_a) empB hpE hpE (some 0) none (.findStart (.insert 2 1)) .idle H1
  have r2 := hmStepReach r1 (.alloc 0 0 1) s2 ⟨2, rfl, rfl, Or.inl rfl, HashMapState.ext
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl)) rfl rfl
    (funext fun p => by fin_cases p <;> rfl) rfl⟩
  let s3 := mkS (hmMkHeap hd0 n2_a) empB (hmMkHp4 none (some 0) none none) hpE (some 0) none
    (.findAtHead (.insert 2 1)) .idle H1
  have r3 := hmStep s3 0 0 r2 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let s4 := mkS (hmMkHeap hd0 n2_a) empB (hmMkHp4 none (some 0) none none) hpE (some 0) none
    (.findAtHeadVal (.insert 2 1) MarkedPtr.null) .idle H1
  have r4 := hmStep s4 0 0 r3 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let s5 := mkS (hmMkHeap hd0 n2_a) empB (hmMkHp4 none none (some 0) none) hpE (some 0) none
    (.findAfterLoop (.insert 2 1) 0 none none MarkedPtr.null) .idle H1
  have r5 := hmStep s5 0 0 r4 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let s6 := mkS (hmMkHeap hd0 n2_a) empB (hmMkHp4 none none (some 0) none) hpE (some 0) none
    (.insertCAS 2 1 0 none) .idle H1
  have r6 := hmStep s6 0 0 r5 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let s7 := mkS (hmMkHeap hd1 n2_a) empB hpE hpE (some 0) none (.returning true) .idle H1
  have r7 := hmStep s7 0 0 r6 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let H2 := H1 ++ [.resp 0 0 true]
  let s8 := mkS (hmMkHeap hd1 n2_a) empB hpE hpE none none .idle .idle H2
  have r8 := hmStep s8 0 0 r7 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl)
    (funext fun p => by fin_cases p <;> rfl) (funext fun p => by fin_cases p <;> rfl) rfl
  let H3 := H2 ++ [.inv 0 0 (.delete 2)]
  let s9 := mkS (hmMkHeap hd1 n2_a) empB hpE hpE (some 0) none (.findStart (.delete 2)) .idle H3
  have r9 := hmStepReach r8 (.invoke 0 (.delete 2)) s9 ⟨rfl, rfl, HashMapState.ext rfl
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl)
    (funext fun p => by fin_cases p <;> rfl) (funext fun p => by fin_cases p <;> rfl) rfl⟩
  let s10 := mkS (hmMkHeap hd1 n2_a) empB (hmMkHp4 none (some 0) none none) hpE (some 0) none
    (.findAtHead (.delete 2)) .idle H3
  have r10 := hmStep s10 0 0 r9 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let s11 := mkS (hmMkHeap hd1 n2_a) empB (hmMkHp4 (some 1) (some 0) none none) hpE (some 0) none
    (.findAtHeadVal (.delete 2) (MarkedPtr.unmarked (some 1))) .idle H3
  have r11 := hmStep s11 0 0 r10 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let s12 := mkS (hmMkHeap hd1 n2_a) empB (hmMkHp4 (some 1) (some 1) (some 0) (some 1)) hpE
    (some 0) none (.findProtectRead (.delete 2) 0 1 1) .idle H3
  have r12 := hmStep s12 0 0 r11 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let s13 := mkS (hmMkHeap hd1 n2_a) empB (hmMkHp4 none (some 1) (some 0) (some 1)) hpE
    (some 0) none (.findProtectVal (.delete 2) 0 1 1 MarkedPtr.null) .idle H3
  have r13 := hmStep s13 0 0 r12 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let s14 := mkS (hmMkHeap hd1 n2_a) empB (hmMkHp4 none (some 1) (some 0) (some 1)) hpE
    (some 0) none (.findAfterLoop (.delete 2) 0 (some 1) (some 1) MarkedPtr.null) .idle H3
  have r14 := hmStep s14 0 0 r13 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let s15 := mkS (hmMkHeap hd1 n2_a) empB (hmMkHp4 none (some 1) (some 0) (some 1)) hpE
    (some 0) none (.deleteMark 2 0 1 MarkedPtr.null) .idle H3
  have r15 := hmStep s15 0 0 r14 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let s16 := mkS (hmMkHeap hd1 n2_m) empB (hmMkHp4 none (some 1) (some 0) (some 1)) hpE
    (some 0) none (.deleteUnlink 0 1 none) .idle H3
  have r16 := hmStep s16 0 0 r15 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let s17 := mkS (hmMkHeap hd0 n2_r) empB hpE hpE (some 0) none (.returning true) .idle H3
  have r17 := hmStep s17 0 0 r16 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let H4 := H3 ++ [.resp 0 0 true]
  let s18 := mkS (hmMkHeap hd0 n2_r) empB hpE hpE none none .idle .idle H4
  have r18 := hmStep s18 0 0 r17 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl)
    (funext fun p => by fin_cases p <;> rfl) (funext fun p => by fin_cases p <;> rfl) rfl
  let b0F := hmMkHeap hd0 n2_f
  let s19 := mkS b0F empB hpE hpE none none .idle .idle H4
  have r19 := hmStepReach r18 (.reclaim 0 1) s19
    ⟨⟨⟨some 2, MarkedPtr.mkMarked none⟩, rfl⟩,
     (fun p i hab => by fin_cases p <;> cases hab),
     HashMapState.ext (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
       rfl rfl rfl rfl⟩
  -- Phase 2: thread 1 inserts `3` into bucket `1` (`mod2Hash 3 = 1`) and starts `Search 3`.
  let H5 := H4 ++ [.inv 1 1 (.insert 3)]
  let s20 := mkS b0F empB hpE hpE none (some 1) .idle (.insertAlloc 3) H5
  have r20 := hmStepReach r19 (.invoke 1 (.insert 3)) s20 ⟨rfl, rfl, HashMapState.ext rfl
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl)
    (funext fun p => by fin_cases p <;> rfl) (funext fun p => by fin_cases p <;> rfl) rfl⟩
  let s21 := mkS b0F (hmMkHeap hd0 n3_a) hpE hpE none (some 1) .idle (.findStart (.insert 3 1)) H5
  have r21 := hmStepReach r20 (.alloc 1 1 1) s21 ⟨3, rfl, rfl, Or.inl rfl, HashMapState.ext
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl)) rfl rfl
    (funext fun p => by fin_cases p <;> rfl) rfl⟩
  let s22 := mkS b0F (hmMkHeap hd0 n3_a) hpE (hmMkHp4 none (some 0) none none) none (some 1)
    .idle (.findAtHead (.insert 3 1)) H5
  have r22 := hmStep s22 1 1 r21 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let s23 := mkS b0F (hmMkHeap hd0 n3_a) hpE (hmMkHp4 none (some 0) none none) none (some 1)
    .idle (.findAtHeadVal (.insert 3 1) MarkedPtr.null) H5
  have r23 := hmStep s23 1 1 r22 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let s24 := mkS b0F (hmMkHeap hd0 n3_a) hpE (hmMkHp4 none none (some 0) none) none (some 1)
    .idle (.findAfterLoop (.insert 3 1) 0 none none MarkedPtr.null) H5
  have r24 := hmStep s24 1 1 r23 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let s25 := mkS b0F (hmMkHeap hd0 n3_a) hpE (hmMkHp4 none none (some 0) none) none (some 1)
    .idle (.insertCAS 3 1 0 none) H5
  have r25 := hmStep s25 1 1 r24 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let s26 := mkS b0F (hmMkHeap hd1 n3_a) hpE hpE none (some 1) .idle (.returning true) H5
  have r26 := hmStep s26 1 1 r25 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let H6 := H5 ++ [.resp 1 1 true]
  let s27 := mkS b0F (hmMkHeap hd1 n3_a) hpE hpE none none .idle .idle H6
  have r27 := hmStep s27 1 1 r26 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl)
    (funext fun p => by fin_cases p <;> rfl) (funext fun p => by fin_cases p <;> rfl) rfl
  let H7 := H6 ++ [.inv 1 1 (.search 3)]
  let s28 := mkS b0F (hmMkHeap hd1 n3_a) hpE hpE none (some 1) .idle (.findStart (.search 3)) H7
  have r28 := hmStepReach r27 (.invoke 1 (.search 3)) s28 ⟨rfl, rfl, HashMapState.ext rfl
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl)
    (funext fun p => by fin_cases p <;> rfl) (funext fun p => by fin_cases p <;> rfl) rfl⟩
  let s29 := mkS b0F (hmMkHeap hd1 n3_a) hpE (hmMkHp4 none (some 0) none none) none (some 1)
    .idle (.findAtHead (.search 3)) H7
  have r29 := hmStep s29 1 1 r28 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let s30 := mkS b0F (hmMkHeap hd1 n3_a) hpE (hmMkHp4 (some 1) (some 0) none none) none (some 1)
    .idle (.findAtHeadVal (.search 3) (MarkedPtr.unmarked (some 1))) H7
  have r30 := hmStep s30 1 1 r29 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  let s31 := mkS b0F (hmMkHeap hd1 n3_a) hpE (hmMkHp4 (some 1) (some 1) (some 0) (some 1)) none
    (some 1) .idle (.findProtectRead (.search 3) 0 1 1) H7
  have r31 := hmStep s31 1 1 r30 rfl (fun h => by cases h) (fun _ h => by cases h)
    (hmEqFin2Heap rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl))
    (hmEqFin2Hp4 fun p i => by fin_cases p <;> fin_cases i <;> rfl) rfl
    (funext fun p => by fin_cases p <;> rfl) rfl
  have hth31 : (projBucket s31 1).threads 1 = .findProtectRead (.search 3) 0 1 1 := rfl
  exact ⟨s31, r31, rfl, ⟨⟨some 3, MarkedPtr.null⟩, rfl, rfl⟩,
    ⟨rfl, by rw [DerefAddrs_of_findProtectRead hth31]; simp⟩,
    scotHashMap_isLinearizable r31⟩

end Papers.arxiv_2504_06254
