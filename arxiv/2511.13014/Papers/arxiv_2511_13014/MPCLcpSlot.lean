module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Maximal Palindromes in
   MPC: Simple and Optimal", arXiv:2511.13014, https://arxiv.org/abs/2511.13014. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13014.BlockDecomp
public import Papers.arxiv_2511_13014.DataReplication
public import Papers.arxiv_2511_13014.KarpRabin
public import Papers.arxiv_2511_13014.LcpReduction
public import Papers.arxiv_2511_13014.ParallelModels

/-!
# MPC Modular-Decomposition Setup and 17-Round Batched LCP Slot

Defines the concrete machine state `PalMPCState`, message alphabet `PalMPCMsg`, lifted 3-round
data replication (`liftRepRound`), Round 1 rolling Karp–Rabin modular decomposition
(`mpcBuildModDecompRound`), and the 17-round batched LCP query slot (`mpcLcpSlotRounds`) used by
Theorem 3.6 (`the:main`) of Solon P. Pissis, *Maximal Palindromes in MPC: Simple and Optimal*
(`arXiv:2511.13014`).

## Main definitions

* `Papers.arxiv_2511_13014.PalMPCState`, `PalMPCMsg`: state and message types of the MPC
  algorithm.
* `Papers.arxiv_2511_13014.mpcBuildModDecompRound`: 1-round rolling Fact 2.3 modular
  decomposition of `S' = S · S^R`.
* `Papers.arxiv_2511_13014.mpcLcpSlotRounds`: 17-round batched LCP query slot (`4` lifted
  3-round data replications plus `5` local staging/scanning/finishing rounds).

## Main results

* `Papers.arxiv_2511_13014.mpcBuildModDecompRound_spec`: exactness and resource bounds for
  Round 1.
* `Papers.arxiv_2511_13014.mpcLcpSlotRounds_spec`: unconditional state-invariant, local-memory,
  and total-work bounds for every key `x`, plus exact LCP output whenever `x` is
  length-`M`-collision-free on `S' = S · S^R`.
-/

public section

namespace Papers.arxiv_2511_13014

open Cslib.Algorithms.Lean.Palindrome

/-! ### Part 1: Protocol State, Messages, and Lifted 3-Round Data Replication -/

/-- Local state of each machine in the MPC maximal-palindromes algorithm. -/
structure PalMPCState (M p : ℕ) where
  /-- Input length `n = |S|`. -/
  n : ℕ
  /-- Local superblock `F_k` (length `≤ 4ℓ'`). -/
  superblock : List ℕ
  /-- Local raw window of `S'` covering `[k * 2ℓ', (k + 2) * 2ℓ')` (length `≤ 4ℓ'`). -/
  rawWin : List ℕ
  /-- Modular-decomposition KR fingerprint table `D_k` (length `≤ 2ℓ'`). -/
  modTab : List (ZMod p)
  /-- Active LCP query pair `(i, j)` for the current query slot. -/
  curQuery : ℕ × ℕ
  /-- Fetched fingerprint table `tabI` for the first query position `i`. -/
  fetchedTabI : List (ZMod p)
  /-- Fetched fingerprint table `tabJ` for the second query position `j`. -/
  fetchedTabJ : List (ZMod p)
  /-- First-stage matched block count `t*`. -/
  matchedBlocks : ℕ
  /-- Fetched raw window `winI` for the current LCP query. -/
  fetchedWinI : List ℕ
  /-- Collected Phase-1 LCP answers (`≤ 2`). -/
  ans1 : List ℕ
  /-- Collected Phase-2 Case-A LCP answers (`≤ 1`). -/
  ans2 : List ℕ
  /-- Embedded data-replication workspace for `ZMod p` fingerprint tables. -/
  repFp : RepState M (ZMod p)
  /-- Embedded data-replication workspace for `ℕ` raw character windows. -/
  repRaw : RepState M ℕ
  /-- Emitted `(center, radius)` pairs for centers owned by this machine (length `≤ 4ℓ' + 1`). -/
  outRadii : List (ℕ × ℕ)

/-- Message payloads exchanged in the MPC maximal-palindromes algorithm. -/
inductive PalMPCMsg (M p : ℕ) where
  /-- Modular-decomposition setup message delivering `(pos, hash)` to machine `pos % M`. -/
  | fpMsg (pos : ℕ) (h : ZMod p) : PalMPCMsg M p
  /-- Embedded data-replication message for `ZMod p` fingerprint tables. -/
  | repFpMsg (m : RepMsg M (ZMod p)) : PalMPCMsg M p
  /-- Embedded data-replication message for `ℕ` raw windows. -/
  | repRawMsg (m : RepMsg M ℕ) : PalMPCMsg M p

/-- Word size of the non-replication fields of `PalMPCState`. -/
@[expose] def palMPCBaseWords {M p : ℕ} (s : PalMPCState M p) : ℕ :=
  s.superblock.length + s.rawWin.length + s.modTab.length +
    s.fetchedTabI.length + s.fetchedTabJ.length + s.fetchedWinI.length +
    s.ans1.length + s.ans2.length + 2 * s.outRadii.length + 10

/-- Formula for `palMPCBaseWords`. -/
theorem palMPCBaseWords_eq {M p : ℕ} (s : PalMPCState M p) :
    palMPCBaseWords s =
      s.superblock.length + s.rawWin.length + s.modTab.length +
        s.fetchedTabI.length + s.fetchedTabJ.length + s.fetchedWinI.length +
        s.ans1.length + s.ans2.length + 2 * s.outRadii.length + 10 := rfl

/-- Total word size of `PalMPCState`. -/
@[expose] def palMPCStateWords {M p : ℕ} (s : PalMPCState M p) : ℕ :=
  palMPCBaseWords s + repStateWords s.repFp + repStateWords s.repRaw

/-- Decomposition of `palMPCStateWords` into base and replication workspaces. -/
theorem palMPCStateWords_eq {M p : ℕ} (s : PalMPCState M p) :
    palMPCStateWords s = palMPCBaseWords s + repStateWords s.repFp + repStateWords s.repRaw := rfl

/-- Word size of `PalMPCMsg`. -/
@[expose] def palMPCMsgWords {M p : ℕ} : PalMPCMsg M p → ℕ
  | .fpMsg _ _ => 2
  | .repFpMsg m => repMsgWords m
  | .repRawMsg m => repMsgWords m

/-- Helper: extract a single element bound from `maxLocalMemRounds` at the end of a round list. -/
theorem palMPCStateWords_runMPCRounds_le {M p : ℕ}
    (rs : List (MPCRound M (PalMPCState M p) (PalMPCMsg M p)))
    (s : Fin M → PalMPCState M p) (B : ℕ)
    (hB : maxLocalMemRounds palMPCStateWords palMPCMsgWords rs s ≤ B) (k : Fin M) :
    palMPCStateWords (runMPCRounds rs s k) ≤ B := by
  induction rs generalizing s with
  | nil =>
    rw [maxLocalMemRounds_nil] at hB
    have hge : ∀ (l : List (Fin M)) (init : ℕ), k ∈ l →
        palMPCStateWords (s k) ≤
          l.foldl (fun acc y => max acc (palMPCStateWords (s y))) init := by
      intro l
      induction l with
      | nil => intro _ hx; simp at hx
      | cons a tl ih =>
        intro init hx
        have hgi : ∀ (l' : List (Fin M)) (u : ℕ),
            u ≤ l'.foldl (fun acc y => max acc (palMPCStateWords (s y))) u := by
          intro l'
          induction l' with
          | nil => intro _; exact le_rfl
          | cons b _ ih' => intro u; exact le_trans (le_max_left _ _) (ih' _)
        rcases List.mem_cons.mp hx with rfl | htl
        · exact le_trans (le_max_right _ _) (hgi tl _)
        · exact ih _ htl
    exact (hge _ 0 (List.mem_finRange k)).trans hB
  | cons r tl ih =>
    rw [maxLocalMemRounds_cons] at hB
    exact ih (r.step s) (le_trans (le_max_right _ _) hB)

/-- Lift a single `mpcDataReplication` round into `PalMPCState` / `PalMPCMsg`. -/
def liftRepRound {M : ℕ} {S Msg Val : Type*}
    (r : MPCRound M (RepState M Val) (RepMsg M Val))
    (getR : S → RepState M Val) (setR : S → RepState M Val → S)
    (injM : RepMsg M Val → Msg) (projM : Msg → Option (RepMsg M Val)) :
    MPCRound M S Msg where
  localStep x st :=
    let res := r.localStep x (getR st)
    (setR st res.1, res.2.1.map fun m => (m.1, injM m.2), res.2.2)
  recvStep x st msgs :=
    let rmsgs := msgs.filterMap fun p => (projM p.2).map fun rm => (p.1, rm)
    let res := r.recvStep x (getR st) rmsgs
    (setR st res.1, res.2)

/-- Lifting preserves exact execution of the embedded `RepState`. -/
theorem liftRepRound_step {M : ℕ} {S Msg Val : Type*}
    (r : MPCRound M (RepState M Val) (RepMsg M Val))
    (getR : S → RepState M Val) (setR : S → RepState M Val → S)
    (injM : RepMsg M Val → Msg) (projM : Msg → Option (RepMsg M Val))
    (hget_set : ∀ s rs, getR (setR s rs) = rs)
    (hproj_inj : ∀ m, projM (injM m) = some m)
    (st : Fin M → S) (y : Fin M) :
    getR ((liftRepRound r getR setR injM projM).step st y) =
      r.step (fun x => getR (st x)) y := by
  rw [MPCRound.step_apply, MPCRound.step_apply]
  unfold liftRepRound
  dsimp only
  rw [hget_set, hget_set]
  congr 2
  rw [MPCRound.inbox_eq_flatMap, MPCRound.inbox_eq_flatMap]
  simp_rw [MPCRound.outgoing_eq]
  rw [List.filterMap_flatMap]
  refine List.flatMap_congr fun x _ => ?_
  rw [List.filter_map, List.map_map, List.filterMap_map]
  have hcomp : ((fun p : Fin M × Msg => (projM p.2).map fun rm => (p.1, rm)) ∘
      (fun m : Fin M × RepMsg M Val => (x, injM m.2))) =
      (fun m : Fin M × RepMsg M Val => some (x, m.2)) := by
    funext m; simp [hproj_inj]
  change ((((r.localStep x (getR (st x))).2.1).filter fun m => m.1 == y).filterMap
      ((fun p : Fin M × Msg => (projM p.2).map fun rm => (p.1, rm)) ∘
        fun m : Fin M × RepMsg M Val => (x, injM m.2))) =
    (((r.localStep x (getR (st x))).2.1).filter fun m => m.1 == y).map fun m => (x, m.2)
  rw [hcomp, show (fun m : Fin M × RepMsg M Val => some (x, m.2)) =
    some ∘ (fun m : Fin M × RepMsg M Val => (x, m.2)) from rfl,
    ← List.filterMap_map, List.filterMap_some]

/-- Lifting preserves exact `sentWords`, `recvWords`, and `localWork`. -/
theorem liftRepRound_comm {M : ℕ} {S Msg Val : Type*}
    (r : MPCRound M (RepState M Val) (RepMsg M Val))
    (getR : S → RepState M Val) (setR : S → RepState M Val → S)
    (injM : RepMsg M Val → Msg) (projM : Msg → Option (RepMsg M Val))
    (msgWords : Msg → ℕ)
    (hget_set : ∀ s rs, getR (setR s rs) = rs)
    (hproj_inj : ∀ m, projM (injM m) = some m)
    (hwords : ∀ m, msgWords (injM m) = repMsgWords m)
    (st : Fin M → S) (x : Fin M) :
    (liftRepRound r getR setR injM projM).sentWords msgWords st x =
      r.sentWords repMsgWords (fun z => getR (st z)) x ∧
    (liftRepRound r getR setR injM projM).recvWords msgWords st x =
      r.recvWords repMsgWords (fun z => getR (st z)) x ∧
    (liftRepRound r getR setR injM projM).localWork msgWords st x =
      r.localWork repMsgWords (fun z => getR (st z)) x := by
  have hsent : (liftRepRound r getR setR injM projM).sentWords msgWords st x =
      r.sentWords repMsgWords (fun z => getR (st z)) x := by
    rw [MPCRound.sentWords_eq_sum, MPCRound.sentWords_eq_sum, MPCRound.outgoing_eq,
      MPCRound.outgoing_eq]
    unfold liftRepRound
    dsimp only
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun m _ => hwords m.2
  have hinbox_eq : ((liftRepRound r getR setR injM projM).inbox st x) =
      (r.inbox (fun z => getR (st z)) x).map fun p => (p.1, injM p.2) := by
    rw [MPCRound.inbox_eq_flatMap, MPCRound.inbox_eq_flatMap]
    simp_rw [MPCRound.outgoing_eq]
    unfold liftRepRound
    dsimp only
    rw [List.map_flatMap]
    refine List.flatMap_congr fun z _ => ?_
    rw [List.filter_map, List.map_map, List.map_map]
    rfl
  have hrecv : (liftRepRound r getR setR injM projM).recvWords msgWords st x =
      r.recvWords repMsgWords (fun z => getR (st z)) x := by
    rw [MPCRound.recvWords_eq_sum, MPCRound.recvWords_eq_sum, hinbox_eq, List.map_map]
    congr 1
    refine List.map_congr_left fun m _ => hwords m.2
  have hwork : (liftRepRound r getR setR injM projM).localWork msgWords st x =
      r.localWork repMsgWords (fun z => getR (st z)) x := by
    rw [MPCRound.localWork_eq, MPCRound.localWork_eq, hsent, hrecv, hinbox_eq]
    congr 2
    unfold liftRepRound
    dsimp only
    rw [hget_set, List.filterMap_map]
    have hcomp : ((fun p : Fin M × Msg => (projM p.2).map fun rm => (p.1, rm)) ∘
        fun p : Fin M × RepMsg M Val => (p.1, injM p.2)) = some := by
      funext p; simp [hproj_inj]
    congr 1
    rw [hcomp, List.filterMap_some]
  exact ⟨hsent, hrecv, hwork⟩

/-- Generic specification of running the 3 lifted replication rounds `[r1, r2, r3]` inside any
ambient state `S` whose word size decomposes as `baseWords s + repStateWords (getR s)` with
`baseWords (setR s rr) = baseWords s` and `setR (setR s r₁) r₂ = setR s r₂`. -/
private theorem liftRep3_spec {M S_max : ℕ} {S Msg Val : Type*}
    (stateWords : S → ℕ) (baseWords : S → ℕ) (msgWords : Msg → ℕ)
    (getR : S → RepState M Val) (setR : S → RepState M Val → S)
    (injM : RepMsg M Val → Msg) (projM : Msg → Option (RepMsg M Val))
    (hget_set : ∀ s rr, getR (setR s rr) = rr)
    (hset_set : ∀ s r₁ r₂, setR (setR s r₁) r₂ = setR s r₂)
    (hdecomp : ∀ s, stateWords s = baseWords s + repStateWords (getR s))
    (hbase_set : ∀ s rr, baseWords (setR s rr) = baseWords s)
    (hproj_inj : ∀ m, projM (injM m) = some m)
    (hwords : ∀ m, msgWords (injM m) = repMsgWords m)
    (D : Fin M → List Val) (q : Fin M → Fin M) (Bbase : ℕ)
    (hD : ∀ k, (D k).length ≤ S_max) (hMS : M ≤ S_max)
    (st : Fin M → S)
    (hinit : ∀ k, getR (st k) = ⟨D k, q k, [], none, []⟩)
    (hbase : ∀ k, baseWords (st k) ≤ Bbase) :
    let r1 := liftRepRound (repRound1 M Val) getR setR injM projM
    let r2 := liftRepRound (repRound2 M Val) getR setR injM projM
    let r3 := liftRepRound (repRound3 M Val) getR setR injM projM
    let st' := runMPCRounds [r1, r2, r3] st
    (∀ k, ∃ rr : RepState M Val, st' k = setR (st k) rr ∧ rr.result = D (q k)) ∧
    maxLocalMemRounds stateWords msgWords [r1, r2, r3] st ≤ Bbase + 6 * S_max + 10 ∧
    totalWorkRounds msgWords [r1, r2, r3] st ≤ M * (25 * S_max + 24) := by
  dsimp only
  set r1 := liftRepRound (repRound1 M Val) getR setR injM projM
  set r2 := liftRepRound (repRound2 M Val) getR setR injM projM
  set r3 := liftRepRound (repRound3 M Val) getR setR injM projM
  set rs0 : Fin M → RepState M Val := fun k => ⟨D k, q k, [], none, []⟩
  set rs1 := (repRound1 M Val).step rs0
  set rs2 := (repRound2 M Val).step rs1
  set rs3 := (repRound3 M Val).step rs2
  set st1 := r1.step st
  set st2 := r2.step st1
  set st3 := r3.step st2
  have hg0 : (fun k => getR (st k)) = rs0 := funext hinit
  have hstep_set : ∀ (r : MPCRound M (RepState M Val) (RepMsg M Val)) (s : Fin M → S) (k : Fin M),
      (liftRepRound r getR setR injM projM).step s k =
        setR (s k) (r.step (fun z => getR (s z)) k) := by
    intro r s k
    rw [MPCRound.step_apply]
    unfold liftRepRound
    dsimp only
    rw [hset_set]
    congr 1
    have h1 := liftRepRound_step r getR setR injM projM hget_set hproj_inj s k
    rw [MPCRound.step_apply] at h1
    unfold liftRepRound at h1
    dsimp only at h1
    rw [hget_set] at h1
    exact h1
  have hst1_eq : ∀ k, st1 k = setR (st k) (rs1 k) := fun k => by
    dsimp only [st1, r1, rs1]
    rw [hstep_set, hg0]
  have hg1 : (fun k => getR (st1 k)) = rs1 := funext fun k => by rw [hst1_eq, hget_set]
  have hst2_eq : ∀ k, st2 k = setR (st k) (rs2 k) := fun k => by
    dsimp only [st2, r2, rs2]
    rw [hstep_set, hg1, hst1_eq, hset_set]
  have hg2 : (fun k => getR (st2 k)) = rs2 := funext fun k => by rw [hst2_eq, hget_set]
  have hst3_eq : ∀ k, st3 k = setR (st k) (rs3 k) := fun k => by
    dsimp only [st3, r3, rs3]
    rw [hstep_set, hg2, hst2_eq, hset_set]
  have hg3 : (fun k => getR (st3 k)) = rs3 := funext fun k => by rw [hst3_eq, hget_set]
  have hcorr : ∀ k, ∃ rr : RepState M Val, st3 k = setR (st k) rr ∧ rr.result = D (q k) := fun k =>
    ⟨rs3 k, hst3_eq k, congrFun (mpcDataReplication_correct D q) k⟩
  have hres := mpcDataReplication_resources D q hD hMS
  have hloc_lift : ∀ (r : MPCRound M (RepState M Val) (RepMsg M Val))
      (s : Fin M → S) (rs : Fin M → RepState M Val) (B : ℕ),
      (∀ k, getR (s k) = rs k) →
      (∀ k, baseWords (s k) ≤ Bbase) →
      (∀ k, r.localMem repStateWords repMsgWords rs k ≤ B) →
      (List.finRange M).foldl
        (fun acc x =>
          max acc ((liftRepRound r getR setR injM projM).localMem stateWords msgWords s x))
        0 ≤ Bbase + B := by
    intro r s rs B hgs hbs hrb
    refine foldl_max_finRange_le fun k => ?_
    rw [MPCRound.localMem_eq]
    have hcomm := liftRepRound_comm r getR setR injM projM msgWords hget_set hproj_inj hwords s k
    have hgs_fun : (fun z => getR (s z)) = rs := funext hgs
    rw [hcomm.1, hcomm.2.1, hgs_fun]
    have hs1 : stateWords (s k) = baseWords (s k) + repStateWords (rs k) := by
      rw [hdecomp, hgs]
    have hs2 : stateWords ((liftRepRound r getR setR injM projM).localStep k (s k)).1 =
        baseWords (s k) + repStateWords (r.localStep k (rs k)).1 := by
      unfold liftRepRound; dsimp only
      rw [hdecomp, hbase_set, hget_set, hgs]
    have hs3 : stateWords ((liftRepRound r getR setR injM projM).step s k) =
        baseWords (s k) + repStateWords (r.step rs k) := by
      rw [hstep_set, hdecomp, hbase_set, hget_set, hgs_fun]
    have hrbk := hrb k
    rw [MPCRound.localMem_eq] at hrbk
    have hbk := hbs k
    rw [hs1, hs2, hs3]
    omega
  have hfold_elem : ∀ {f : Fin M → ℕ} {B : ℕ},
      (List.finRange M).foldl (fun acc x => max acc (f x)) 0 ≤ B → ∀ k : Fin M, f k ≤ B := by
    intro f B hle k
    have hge : ∀ (l : List (Fin M)) (init : ℕ) (x : Fin M),
        x ∈ l → f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
      intro l
      induction l with
      | nil => intro _ _ hx; simp at hx
      | cons a tl ih =>
        intro init x hx
        have hge_init : ∀ (l' : List (Fin M)) (u : ℕ),
            u ≤ l'.foldl (fun acc y => max acc (f y)) u := by
          intro l'
          induction l' with
          | nil => intro u; exact le_rfl
          | cons b tl' ih' => intro u; exact le_trans (le_max_left u (f b)) (ih' _)
        rcases List.mem_cons.mp hx with rfl | htl
        · exact le_trans (le_max_right init (f x)) (hge_init tl _)
        · exact ih _ x htl
    exact (hge (List.finRange M) 0 k (List.mem_finRange k)).trans hle
  have hrm := hres.2.1
  rw [MPCProtocol.maxLocalMem_eq, mpcDataReplication_stateWords, mpcDataReplication_msgWords,
    mpcDataReplication_rounds] at hrm
  have hinit_rs0 : (mpcDataReplication M Val).init (D, q) = rs0 := rfl
  rw [hinit_rs0] at hrm
  simp only [maxLocalMemRounds_cons, maxLocalMemRounds_nil] at hrm
  have hr1_b : ∀ k, (repRound1 M Val).localMem repStateWords repMsgWords rs0 k ≤ 6 * S_max + 10 :=
    hfold_elem (le_trans (le_max_left _ _) hrm)
  have hr2_b : ∀ k, (repRound2 M Val).localMem repStateWords repMsgWords rs1 k ≤ 6 * S_max + 10 :=
    hfold_elem (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hrm))
  have hr3_b : ∀ k, (repRound3 M Val).localMem repStateWords repMsgWords rs2 k ≤ 6 * S_max + 10 :=
    hfold_elem (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hrm)))
  have hrs3_b : ∀ k, repStateWords (rs3 k) ≤ 6 * S_max + 10 :=
    hfold_elem (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hrm)))
  have hloc : maxLocalMemRounds stateWords msgWords [r1, r2, r3] st ≤ Bbase + 6 * S_max + 10 := by
    simp only [maxLocalMemRounds_cons, maxLocalMemRounds_nil]
    have hb1 : ∀ k, baseWords (st1 k) ≤ Bbase := fun k => by
      rw [hst1_eq, hbase_set]; exact hbase k
    have hb2 : ∀ k, baseWords (st2 k) ≤ Bbase := fun k => by
      rw [hst2_eq, hbase_set]; exact hbase k
    have h1 := hloc_lift (repRound1 M Val) st rs0 (6 * S_max + 10) hinit hbase hr1_b
    have h2 := hloc_lift (repRound2 M Val) st1 rs1 (6 * S_max + 10) (congrFun hg1) hb1 hr2_b
    have h3 := hloc_lift (repRound3 M Val) st2 rs2 (6 * S_max + 10) (congrFun hg2) hb2 hr3_b
    have h4 : (List.finRange M).foldl (fun acc x => max acc (stateWords (st3 x))) 0 ≤
        Bbase + (6 * S_max + 10) := by
      refine foldl_max_finRange_le fun k => ?_
      rw [hdecomp, hst3_eq, hbase_set, hget_set]
      have := hbase k; have := hrs3_b k; omega
    have hassoc : Bbase + (6 * S_max + 10) = Bbase + 6 * S_max + 10 := by omega
    rw [hassoc] at h1 h2 h3 h4
    exact max_le h1 (max_le h2 (max_le h3 h4))
  have hwrk : totalWorkRounds msgWords [r1, r2, r3] st ≤ M * (25 * S_max + 24) := by
    have hrt := hres.2.2.2
    rw [MPCProtocol.totalTime_eq, mpcDataReplication_stateWords, mpcDataReplication_msgWords,
      mpcDataReplication_rounds, hinit_rs0] at hrt
    have htw_eq : totalWorkRounds msgWords [r1, r2, r3] st =
        totalWorkRounds repMsgWords [repRound1 M Val, repRound2 M Val, repRound3 M Val] rs0 := by
      simp only [totalWorkRounds_cons, totalWorkRounds_nil, add_zero]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        have h := (liftRepRound_comm (repRound1 M Val) getR setR injM projM msgWords
          hget_set hproj_inj hwords st k).2.2
        rwa [hg0] at h
      · congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          have h := (liftRepRound_comm (repRound2 M Val) getR setR injM projM msgWords
            hget_set hproj_inj hwords st1 k).2.2
          rwa [hg1] at h
        · refine Finset.sum_congr rfl fun k _ => ?_
          have h := (liftRepRound_comm (repRound3 M Val) getR setR injM projM msgWords
            hget_set hproj_inj hwords st2 k).2.2
          rwa [hg2] at h
    rw [htw_eq]
    omega
  exact ⟨hcorr, hloc, hwrk⟩

/-! ### Part 2: Round 1 (Modular Decomposition Setup) and 17-Round Batched LCP Slots -/

/-- Rolling Karp–Rabin hashes of all `2ℓ'` length-`M` fragments starting inside machine `k`'s
window `win = S'.extract (k * 2ℓ') ((k + 2) * 2ℓ')` (using Fact 2.3 in `O(1)` ops per slide). -/
def rollingHashes (p M : ℕ) (x : (ZMod p)ˣ) (win : List ℕ) (count : ℕ) : List (ZMod p) :=
  (List.range count).map fun u => krHash p (x : ZMod p) (win.extract u (u + M))

/-- Round 1 (`mpcBuildModDecompRound`): each machine `k` computes all `2ℓ'` length-`M` KR
fingerprints starting at positions `k * 2ℓ' + u` (`u < 2ℓ'`) via rolling Fact 2.3 and routes
each `(pos, hash)` to machine `pos % M` to assemble `modDecompTable`. -/
def mpcBuildModDecompRound (M p ℓ' : ℕ) (hM : 0 < M) (x : (ZMod p)ˣ) :
    MPCRound M (PalMPCState M p) (PalMPCMsg M p) where
  localStep k st :=
    let basePos := k.val * (2 * ℓ')
    let hashes := rollingHashes p M x st.rawWin (2 * ℓ')
    let out : List (Fin M × PalMPCMsg M p) :=
      (List.range (2 * ℓ')).map fun u =>
        let pos := basePos + u
        (⟨pos % M, Nat.mod_lt pos hM⟩, PalMPCMsg.fpMsg pos (hashes.getD u 0))
    (st, out, M + 2 * ℓ' * (2 * fastKROpCount) + 4)
  recvStep y st msgs :=
    let pairs := msgs.filterMap fun m =>
      match m.2 with
      | PalMPCMsg.fpMsg pos h => some (pos, h)
      | _ => none
    let tab := (List.range (2 * ℓ')).map fun t =>
      match pairs.find? fun ph => ph.1 == y.val + t * M with
      | some (_, h) => h
      | none => 0
    ({ st with modTab := tab }, msgs.length + 2 * ℓ' + 4)

/-- Correctness and resource bounds of Round 1 (`mpcBuildModDecompRound`). -/
theorem mpcBuildModDecompRound_spec {M p ℓ' : ℕ} (hM : 0 < M) (hMℓ : M ≤ ℓ')
    (x : (ZMod p)ˣ) (S : List ℕ) (st0 : Fin M → PalMPCState M p)
    (hwin : ∀ k : Fin M, (st0 k).rawWin = rawWindow (doubled S) ℓ' k.val)
    (hinit_w : ∀ k : Fin M, palMPCStateWords (st0 k) ≤ 10 * ℓ' + 16) :
    let rd := mpcBuildModDecompRound M p ℓ' hM x
    let st1 := rd.step st0
    (∀ y : Fin M,
      st1 y = { st0 y with modTab := modDecompTable p (x : ZMod p) (doubled S) M ℓ' y }) ∧
    (∀ k : Fin M, rd.localMem palMPCStateWords palMPCMsgWords st0 k ≤ 12 * ℓ' + 16) ∧
    (∀ k : Fin M, rd.localWork palMPCMsgWords st0 k ≤ 36 * ℓ' + 12) := by
  dsimp only
  set rd := mpcBuildModDecompRound M p ℓ' hM x
  set S' := doubled S
  have hextract_win : ∀ (k u : ℕ), u < 2 * ℓ' →
      (rawWindow S' ℓ' k).extract u (u + M) =
        S'.extract (k * (2 * ℓ') + u) (k * (2 * ℓ') + u + M) := by
    intro k u hu
    rw [rawWindow_eq_extract]
    simp only [List.extract_eq_take_drop, List.drop_take, List.drop_drop, List.take_take]
    have h1 : (k + 2) * (2 * ℓ') - k * (2 * ℓ') - u = 4 * ℓ' - u := by
      have : (k + 2) * (2 * ℓ') = k * (2 * ℓ') + 4 * ℓ' := by ring
      omega
    rw [h1, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.min_eq_left (by omega)]
  have hinbox_len : ∀ y : Fin M, (rd.inbox st0 y).length = 2 * ℓ' ∧
      ∀ p ∈ rd.inbox st0 y, palMPCMsgWords p.2 = 2 := by
    intro y
    have h2 : ∀ p ∈ rd.inbox st0 y, palMPCMsgWords p.2 = 2 := by
      intro msg hmsg
      rw [MPCRound.inbox_eq_flatMap, List.mem_flatMap] at hmsg
      obtain ⟨k, _, hk⟩ := hmsg
      rw [List.mem_map] at hk; obtain ⟨m, hm, rfl⟩ := hk
      rw [List.mem_filter, MPCRound.outgoing_eq] at hm
      unfold rd mpcBuildModDecompRound at hm
      rw [List.mem_map] at hm
      obtain ⟨⟨u, _, rfl⟩, _⟩ := hm; rfl
    refine ⟨?_, h2⟩
    have hbij : (rd.inbox st0 y).length =
        ((List.range (M * (2 * ℓ'))).filter fun pos => pos % M == y.val).length := by
      rw [MPCRound.inbox_eq_flatMap]
      simp_rw [MPCRound.outgoing_eq]
      unfold rd mpcBuildModDecompRound
      rw [List.length_flatMap]
      have hpart : ∀ m : ℕ,
          ((List.range (m * (2 * ℓ'))).filter fun pos => pos % M == y.val).length =
            ((List.range m).map fun k =>
              ((List.range (2 * ℓ')).filter
                fun u => (k * (2 * ℓ') + u) % M == y.val).length).sum := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.succ_mul, List.range_add, List.filter_append, List.length_append, ih,
            List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, List.filter_map, List.length_map]
          rfl
      rw [hpart M]
      have hfin : (List.finRange M).map Fin.val = List.range M := List.map_coe_finRange_eq_range
      rw [← hfin, List.map_map]
      congr 1
      refine List.map_congr_left fun k _ => ?_
      rw [List.length_map, List.filter_map, List.length_map]
      rfl
    rw [hbij]
    have hcount : ∀ r : ℕ,
        ((List.range (r * M)).filter fun pos => pos % M == y.val).length = r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.succ_mul, List.range_add, List.filter_append, List.length_append, ih,
          List.filter_map, List.length_map]
        have h1 : ((List.range M).filter fun u => (r * M + u) % M == y.val) = [y.val] := by
          have hnd : ((List.range M).filter fun u => (r * M + u) % M == y.val).Nodup :=
            List.nodup_range.filter _
          have hmem : ∀ u, u ∈ (List.range M).filter (fun u => (r * M + u) % M == y.val) ↔
              u = y.val := by
            intro u
            simp only [List.mem_filter, List.mem_range, beq_iff_eq, Nat.mul_add_mod_self_right]
            constructor
            · rintro ⟨hu, hmod⟩; rwa [Nat.mod_eq_of_lt hu] at hmod
            · rintro rfl; exact ⟨y.isLt, Nat.mod_eq_of_lt y.isLt⟩
          cases hf : (List.range M).filter (fun u => (r * M + u) % M == y.val) with
          | nil => have := (hmem y.val).mpr rfl; rw [hf] at this; simp at this
          | cons a tl =>
            have ha := (hmem a).mp (hf ▸ List.mem_cons_self)
            subst ha
            cases tl with
            | nil => rfl
            | cons b _ =>
              have hb := (hmem b).mp (hf ▸ List.mem_cons_of_mem _ List.mem_cons_self)
              rw [hf, List.nodup_cons] at hnd
              exact absurd (hb ▸ List.mem_cons_self) hnd.1
        change r + ((List.range M).filter fun u => (r * M + u) % M == y.val).length = r + 1
        rw [h1]; rfl
    rw [show M * (2 * ℓ') = (2 * ℓ') * M by ring, hcount (2 * ℓ')]
  have hst1_eq : ∀ y : Fin M,
      rd.step st0 y = { st0 y with modTab := modDecompTable p (x : ZMod p) S' M ℓ' y } := by
    intro y
    rw [MPCRound.step_apply]
    unfold rd mpcBuildModDecompRound
    dsimp only
    congr 1
    rw [modDecompTable_eq_map]
    refine List.map_congr_left fun t ht => ?_
    rw [List.mem_range] at ht
    set pos := y.val + t * M
    have hpos_lt : pos < M * (2 * ℓ') := by
      have : y.val < M := y.isLt
      dsimp only [pos]
      nlinarith
    have hpos_mod : pos % M = y.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.isLt]
    set k_val := pos / (2 * ℓ')
    set u := pos % (2 * ℓ')
    have hk_lt : k_val < M := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * ℓ')]; nlinarith
    have hu_lt : u < 2 * ℓ' := Nat.mod_lt pos (by omega)
    have hku_eq : k_val * (2 * ℓ') + u = pos := by
      have := Nat.div_add_mod pos (2 * ℓ'); rw [mul_comm] at this; exact this
    set hval := krHash p (x : ZMod p) (S'.extract pos (pos + M))
    set pairs := (rd.inbox st0 y).filterMap fun m =>
      match m.2 with
      | PalMPCMsg.fpMsg p0 h => some (p0, h)
      | _ => none
    have hmem : (pos, hval) ∈ pairs := by
      rw [List.mem_filterMap]
      refine ⟨(⟨k_val, hk_lt⟩, PalMPCMsg.fpMsg pos hval), ?_, rfl⟩
      rw [MPCRound.inbox_eq_flatMap, List.mem_flatMap]
      refine ⟨⟨k_val, hk_lt⟩, List.mem_finRange _, ?_⟩
      rw [List.mem_map]
      refine ⟨(y, PalMPCMsg.fpMsg pos hval), ?_, rfl⟩
      rw [List.mem_filter]
      refine ⟨?_, by simp⟩
      rw [MPCRound.outgoing_eq]
      unfold rd mpcBuildModDecompRound
      rw [List.mem_map]
      refine ⟨u, List.mem_range.mpr hu_lt, ?_⟩
      simp only [hku_eq]
      congr 1
      · exact Fin.ext hpos_mod
      · congr 1
        unfold rollingHashes
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hu_lt),
          Option.getD_some, List.getElem_map, List.getElem_range, hwin ⟨k_val, hk_lt⟩,
          hextract_win k_val u hu_lt, hku_eq]
    have huniq : ∀ q ∈ pairs, q.1 = pos → q.2 = hval := by
      intro q hq hq1
      rw [List.mem_filterMap] at hq
      obtain ⟨⟨k', msg⟩, hmsg_in, hmatch⟩ := hq
      rw [MPCRound.inbox_eq_flatMap, List.mem_flatMap] at hmsg_in
      obtain ⟨k'', _, hk''⟩ := hmsg_in
      rw [List.mem_map] at hk''; obtain ⟨m', hm', hm'_eq⟩ := hk''
      injection hm'_eq with _ hmsg_eq; subst hmsg_eq
      rw [List.mem_filter, MPCRound.outgoing_eq] at hm'
      unfold rd mpcBuildModDecompRound at hm'
      rw [List.mem_map] at hm'
      obtain ⟨⟨u', hu', rfl⟩, _⟩ := hm'
      rw [List.mem_range] at hu'
      simp only [Option.some.injEq] at hmatch
      subst hmatch
      dsimp only at hq1 ⊢
      unfold rollingHashes
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hu'),
        Option.getD_some, List.getElem_map, List.getElem_range, hwin k'',
        hextract_win k''.val u' hu', hq1]
    change (match pairs.find? (fun ph => ph.1 == pos) with | some (_, h) => h | none => 0) = _
    cases hf : pairs.find? (fun ph => ph.1 == pos) with
    | none =>
      have := List.find?_eq_none.mp hf (pos, hval) hmem
      simp at this
    | some ph =>
      have h1 := List.mem_of_find?_eq_some hf
      have h2 := List.find?_some hf
      rw [beq_iff_eq] at h2
      have h3 := huniq ph h1 h2
      dsimp only
      rw [h3]
      dsimp only [hval]
      have heq_end : pos + M = y.val + (t + 1) * M := by dsimp [pos]; ring
      rw [heq_end]
  have hsent : ∀ k : Fin M, rd.sentWords palMPCMsgWords st0 k = 4 * ℓ' := by
    intro k
    rw [MPCRound.sentWords_eq_sum, MPCRound.outgoing_eq]
    unfold rd mpcBuildModDecompRound
    dsimp only
    rw [List.map_map]
    have hconst : ((List.range (2 * ℓ')).map fun _ => (2 : ℕ)).sum = 4 * ℓ' := by
      have : ∀ r, ((List.range r).map fun _ => (2 : ℕ)).sum = 2 * r := by
        intro r; induction r with | zero => simp | succ r ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih]; simp; omega
      rw [this (2 * ℓ')]; omega
    exact hconst
  have hrecv : ∀ y : Fin M, rd.recvWords palMPCMsgWords st0 y = 4 * ℓ' := by
    intro y
    obtain ⟨hlen, hall⟩ := hinbox_len y
    rw [MPCRound.recvWords_eq_sum]
    have hmap : ((rd.inbox st0 y).map fun m => palMPCMsgWords m.2) = List.replicate (2 * ℓ') 2 := by
      apply List.eq_replicate_iff.mpr
      exact ⟨by rw [List.length_map, hlen], fun a ha => by
        rw [List.mem_map] at ha; obtain ⟨p, hp, rfl⟩ := ha; exact hall p hp⟩
    rw [hmap, List.sum_replicate, smul_eq_mul]; omega
  refine ⟨hst1_eq, fun k => ?_, fun k => ?_⟩
  · rw [MPCRound.localMem_eq]
    have h0 := hinit_w k
    have hs := hsent k
    have hr := hrecv k
    have hmid : (rd.localStep k (st0 k)).1 = st0 k := rfl
    have h1w : palMPCStateWords (rd.step st0 k) ≤ 12 * ℓ' + 16 := by
      rw [hst1_eq k]
      unfold palMPCStateWords palMPCBaseWords at h0 ⊢
      simp only [length_modDecompTable]
      omega
    rw [hmid]
    omega
  · rw [MPCRound.localWork_eq]
    have hs := hsent k
    have hr := hrecv k
    have hlen := (hinbox_len k).1
    have hkr := fastKROpCount_le
    have hmul : 2 * ℓ' * (2 * fastKROpCount) ≤ 20 * ℓ' := by nlinarith
    change (M + 2 * ℓ' * (2 * fastKROpCount) + 4) + ((rd.inbox st0 k).length + 2 * ℓ' + 4) +
      rd.sentWords palMPCMsgWords st0 k + rd.recvWords palMPCMsgWords st0 k ≤ 36 * ℓ' + 12
    omega

/-- One 17-round batched LCP query slot in MPC (`4` lifted 3-round data replications plus `5`
local staging/scanning/finishing rounds). -/
def mpcLcpSlotRounds (M p ℓ' : ℕ) (hM : 0 < M)
    (loadQuery : Fin M → PalMPCState M p → ℕ × ℕ)
    (storeAns : PalMPCState M p → ℕ → PalMPCState M p) :
    List (MPCRound M (PalMPCState M p) (PalMPCMsg M p)) :=
  let emptyFp : RepState M (ZMod p) := ⟨[], ⟨0, hM⟩, [], none, []⟩
  let emptyRaw : RepState M ℕ := ⟨[], ⟨0, hM⟩, [], none, []⟩
  let stageI : MPCRound M (PalMPCState M p) (PalMPCMsg M p) := {
    localStep := fun x st =>
      let q := loadQuery x st
      let tgt : Fin M := ⟨q.1 % M, Nat.mod_lt _ hM⟩
      ({ st with curQuery := q, repFp := ⟨st.modTab, tgt, [], none, []⟩, repRaw := emptyRaw },
        [], st.modTab.length + 4)
    recvStep := fun _ st _ => (st, 1)
  }
  let projFp : PalMPCMsg M p → Option (RepMsg M (ZMod p)) := fun
    | .repFpMsg m => some m
    | _ => none
  let projRaw : PalMPCMsg M p → Option (RepMsg M ℕ) := fun
    | .repRawMsg m => some m
    | _ => none
  let liftFp (r : MPCRound M (RepState M (ZMod p)) (RepMsg M (ZMod p))) :=
    liftRepRound r PalMPCState.repFp (fun s rr => { s with repFp := rr })
      PalMPCMsg.repFpMsg projFp
  let liftRaw (r : MPCRound M (RepState M ℕ) (RepMsg M ℕ)) :=
    liftRepRound (S := PalMPCState M p) r PalMPCState.repRaw (fun s rr => { s with repRaw := rr })
      PalMPCMsg.repRawMsg projRaw
  let stageJ : MPCRound M (PalMPCState M p) (PalMPCMsg M p) := {
    localStep := fun _ st =>
      let tgt : Fin M := ⟨st.curQuery.2 % M, Nat.mod_lt _ hM⟩
      ({ st with fetchedTabI := st.repFp.result, repFp := ⟨st.modTab, tgt, [], none, []⟩ },
        [], st.modTab.length + st.repFp.result.length + 4)
    recvStep := fun _ st _ => (st, 1)
  }
  let stageWinI : MPCRound M (PalMPCState M p) (PalMPCMsg M p) := {
    localStep := fun _ st =>
      let tabJ := st.repFp.result
      let t := scanMatchingBlocks (2 * st.n) M st.curQuery.1 st.curQuery.2 st.fetchedTabI tabJ
        (2 * ℓ') 0
      let i' := st.curQuery.1 + t * M
      let winIdx := min (M - 1) (i' / (2 * ℓ'))
      let tgt : Fin M := ⟨winIdx, by omega⟩
      ({ st with
          fetchedTabJ := tabJ, matchedBlocks := t, repFp := emptyFp,
          repRaw := ⟨st.rawWin, tgt, [], none, []⟩ },
        [], 2 * ℓ' + st.rawWin.length + tabJ.length + 4)
    recvStep := fun _ st _ => (st, 1)
  }
  let stageWinJ : MPCRound M (PalMPCState M p) (PalMPCMsg M p) := {
    localStep := fun _ st =>
      let j' := st.curQuery.2 + st.matchedBlocks * M
      let winIdx := min (M - 1) (j' / (2 * ℓ'))
      let tgt : Fin M := ⟨winIdx, by omega⟩
      ({ st with fetchedWinI := st.repRaw.result, repRaw := ⟨st.rawWin, tgt, [], none, []⟩ },
        [], st.rawWin.length + st.repRaw.result.length + 4)
    recvStep := fun _ st _ => (st, 1)
  }
  let finishLcp : MPCRound M (PalMPCState M p) (PalMPCMsg M p) := {
    localStep := fun _ st =>
      let winJ := st.repRaw.result
      let ans := modLcpFromData (2 * st.n) M ℓ' st.curQuery.1 st.curQuery.2
        st.fetchedTabI st.fetchedTabJ st.fetchedWinI winJ
      let st' := storeAns { st with
        fetchedTabI := [], fetchedTabJ := [], fetchedWinI := [],
        repFp := emptyFp, repRaw := emptyRaw } ans
      (st', [], 2 * ℓ' + M + 8)
    recvStep := fun _ st _ => (st, 1)
  }
  [stageI] ++
  [liftFp (repRound1 M (ZMod p)), liftFp (repRound2 M (ZMod p)), liftFp (repRound3 M (ZMod p))] ++
  [stageJ] ++
  [liftFp (repRound1 M (ZMod p)), liftFp (repRound2 M (ZMod p)), liftFp (repRound3 M (ZMod p))] ++
  [stageWinI] ++
  [liftRaw (repRound1 M ℕ), liftRaw (repRound2 M ℕ), liftRaw (repRound3 M ℕ)] ++
  [stageWinJ] ++
  [liftRaw (repRound1 M ℕ), liftRaw (repRound2 M ℕ), liftRaw (repRound3 M ℕ)] ++
  [finishLcp]

/-- Each LCP query slot uses exactly `17` MPC rounds. -/
theorem length_mpcLcpSlotRounds (M p ℓ' : ℕ) (hM : 0 < M)
    (loadQuery : Fin M → PalMPCState M p → ℕ × ℕ)
    (storeAns : PalMPCState M p → ℕ → PalMPCState M p) :
    (mpcLcpSlotRounds M p ℓ' hM loadQuery storeAns).length = 17 := by
  unfold mpcLcpSlotRounds
  rfl

/-- Helper: running a single communication-free local round updates state cleanly and bounds its
memory and work. -/
private theorem localOnlyRound_spec {M p : ℕ}
    (f : Fin M → PalMPCState M p → PalMPCState M p) (w : Fin M → PalMPCState M p → ℕ)
    (st : Fin M → PalMPCState M p) {Bm Bw : ℕ}
    (h1 : ∀ k, palMPCStateWords (st k) ≤ Bm)
    (h2 : ∀ k, palMPCStateWords (f k (st k)) ≤ Bm)
    (hw : ∀ k, w k (st k) ≤ Bw) :
    let rd : MPCRound M (PalMPCState M p) (PalMPCMsg M p) :=
      { localStep := fun k s => (f k s, [], w k s), recvStep := fun _ s _ => (s, 1) }
    runMPCRounds [rd] st = (fun k => f k (st k)) ∧
    maxLocalMemRounds palMPCStateWords palMPCMsgWords [rd] st ≤ Bm ∧
    totalWorkRounds palMPCMsgWords [rd] st ≤ M * (Bw + 1) := by
  dsimp only
  set rd : MPCRound M (PalMPCState M p) (PalMPCMsg M p) :=
    { localStep := fun k s => (f k s, [], w k s), recvStep := fun _ s _ => (s, 1) }
  have hsent : ∀ k, rd.sentWords palMPCMsgWords st k = 0 := fun _ => rfl
  have hrecv : ∀ k, rd.recvWords palMPCMsgWords st k = 0 := fun k => by
    rw [MPCRound.recvWords_eq_sum, MPCRound.inbox_eq_nil_of_outgoing_nil (fun _ => rfl)]
    rfl
  refine ⟨rfl, ?_, ?_⟩
  · refine maxLocalMemRounds_cons_le _ _ _ _ _ (fun k => ?_)
      (maxLocalMemRounds_nil_le _ _ _ fun k => h2 k)
    exact MPCRound.localMem_le (h1 k) (h2 k) (h2 k) (by rw [hsent]; exact Nat.zero_le _)
      (by rw [hrecv]; exact Nat.zero_le _)
  · simp only [totalWorkRounds_cons, totalWorkRounds_nil, add_zero]
    calc
      ∑ k : Fin M, rd.localWork palMPCMsgWords st k ≤ ∑ _k : Fin M, (Bw + 1) :=
        Finset.sum_le_sum fun k _ => by
          rw [MPCRound.localWork_eq, hsent k, hrecv k]
          have := hw k
          change w k (st k) + 1 + 0 + 0 ≤ Bw + 1
          omega
      _ = M * (Bw + 1) := by simp

/-- **Correctness and resource bounds of one 17-round batched LCP query slot** (`mpcLcpSlotRounds`).
Memory, work, and structural state invariants hold unconditionally for EVERY key `x : ZMod p`;
when `x` is length-`M`-collision-free on `doubled S`, the stored answer equals the exact
`lcpAt (doubled S) q.1 q.2`. -/
theorem mpcLcpSlotRounds_spec {M p ℓ' : ℕ} (hM : 0 < M) (hMℓ : M ≤ ℓ')
    {x : ZMod p} {S : List ℕ}
    (hcover : 2 * S.length ≤ 2 * M * ℓ')
    (loadQuery : Fin M → PalMPCState M p → ℕ × ℕ)
    (storeAns : PalMPCState M p → ℕ → PalMPCState M p)
    (hstore_base : ∀ s ans, palMPCBaseWords (storeAns s ans) ≤ palMPCBaseWords s + 1 ∧
      (storeAns s ans).repFp = s.repFp ∧ (storeAns s ans).repRaw = s.repRaw)
    (st0 : Fin M → PalMPCState M p)
    (hst_inv : ∀ k : Fin M,
      (st0 k).n = S.length ∧
      (st0 k).superblock.length ≤ 4 * ℓ' ∧
      (st0 k).rawWin = rawWindow (doubled S) ℓ' k.val ∧
      (st0 k).modTab = modDecompTable p x (doubled S) M ℓ' k ∧
      (st0 k).fetchedTabI = [] ∧ (st0 k).fetchedTabJ = [] ∧ (st0 k).fetchedWinI = [] ∧
      (st0 k).ans1.length + (st0 k).ans2.length ≤ 3 ∧
      (st0 k).outRadii = [] ∧
      repStateWords (st0 k).repFp ≤ 2 ∧ repStateWords (st0 k).repRaw ≤ 2 ∧
      (loadQuery k (st0 k)).1 ≤ 2 * S.length ∧ (loadQuery k (st0 k)).2 ≤ 2 * S.length) :
    let rs := mpcLcpSlotRounds M p ℓ' hM loadQuery storeAns
    let stEnd := runMPCRounds rs st0
    (∀ k : Fin M, ∃ ans : ℕ,
      stEnd k = storeAns { st0 k with
        curQuery := loadQuery k (st0 k),
        matchedBlocks := scanMatchingBlocks (2 * S.length) M
          (loadQuery k (st0 k)).1 (loadQuery k (st0 k)).2
          (modDecompTable p x (doubled S) M ℓ' ⟨(loadQuery k (st0 k)).1 % M, Nat.mod_lt _ hM⟩)
          (modDecompTable p x (doubled S) M ℓ' ⟨(loadQuery k (st0 k)).2 % M, Nat.mod_lt _ hM⟩)
          (2 * ℓ') 0,
        fetchedTabI := [], fetchedTabJ := [], fetchedWinI := [],
        repFp := ⟨[], ⟨0, hM⟩, [], none, []⟩,
        repRaw := ⟨[], ⟨0, hM⟩, [], none, []⟩ } ans ∧
      (IsFixedLenCollisionFree p x (doubled S) M →
        ans = lcpAt (doubled S) (loadQuery k (st0 k)).1 (loadQuery k (st0 k)).2)) ∧
    maxLocalMemRounds palMPCStateWords palMPCMsgWords rs st0 ≤ 50 * ℓ' + 36 ∧
    totalWorkRounds palMPCMsgWords rs st0 ≤ M * (360 * ℓ' + 150) := by
  dsimp only
  set S' := doubled S
  have hS'_len : S'.length = 2 * S.length := length_doubled S
  have hD_fp : ∀ k : Fin M, (modDecompTable p x S' M ℓ' k).length ≤ 2 * ℓ' := fun k => by simp
  have hD_raw : ∀ k : Fin M, (rawWindow S' ℓ' k.val).length ≤ 4 * ℓ' := fun k =>
    length_rawWindow_le S' ℓ' k.val
  have hM_2ℓ : M ≤ 2 * ℓ' := by omega
  have hM_4ℓ : M ≤ 4 * ℓ' := by omega
  set emptyFp : RepState M (ZMod p) := ⟨[], ⟨0, hM⟩, [], none, []⟩
  set emptyRaw : RepState M ℕ := ⟨[], ⟨0, hM⟩, [], none, []⟩
  have hempFp_w : repStateWords emptyFp = 2 := by simp [emptyFp]
  have hempRaw_w : repStateWords emptyRaw = 2 := by simp [emptyRaw]
  have hbase0 : ∀ k : Fin M, palMPCBaseWords (st0 k) ≤ 10 * ℓ' + 13 := fun k => by
    have hk := hst_inv k
    unfold palMPCBaseWords
    rw [hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.1]
    have h1 := length_rawWindow_le S' ℓ' k.val
    simp only [length_modDecompTable, List.length_nil]
    omega
  let projFp : PalMPCMsg M p → Option (RepMsg M (ZMod p)) := fun
    | .repFpMsg m => some m
    | _ => none
  let projRaw : PalMPCMsg M p → Option (RepMsg M ℕ) := fun
    | .repRawMsg m => some m
    | _ => none
  let liftFp (r : MPCRound M (RepState M (ZMod p)) (RepMsg M (ZMod p))) :=
    liftRepRound r PalMPCState.repFp (fun s rr => { s with repFp := rr })
      PalMPCMsg.repFpMsg projFp
  let liftRaw (r : MPCRound M (RepState M ℕ) (RepMsg M ℕ)) :=
    liftRepRound (S := PalMPCState M p) r PalMPCState.repRaw (fun s rr => { s with repRaw := rr })
      PalMPCMsg.repRawMsg projRaw
  let rStageI : MPCRound M (PalMPCState M p) (PalMPCMsg M p) := {
    localStep := fun k st =>
      let q := loadQuery k st
      let tgt : Fin M := ⟨q.1 % M, Nat.mod_lt _ hM⟩
      ({ st with curQuery := q, repFp := ⟨st.modTab, tgt, [], none, []⟩, repRaw := emptyRaw },
        [], st.modTab.length + 4)
    recvStep := fun _ st _ => (st, 1)
  }
  let rStageJ : MPCRound M (PalMPCState M p) (PalMPCMsg M p) := {
    localStep := fun _ st =>
      let tgt : Fin M := ⟨st.curQuery.2 % M, Nat.mod_lt _ hM⟩
      ({ st with fetchedTabI := st.repFp.result, repFp := ⟨st.modTab, tgt, [], none, []⟩ },
        [], st.modTab.length + st.repFp.result.length + 4)
    recvStep := fun _ st _ => (st, 1)
  }
  let rStageWinI : MPCRound M (PalMPCState M p) (PalMPCMsg M p) := {
    localStep := fun _ st =>
      let tabJ := st.repFp.result
      let t := scanMatchingBlocks (2 * st.n) M st.curQuery.1 st.curQuery.2 st.fetchedTabI tabJ
        (2 * ℓ') 0
      let i' := st.curQuery.1 + t * M
      let winIdx := min (M - 1) (i' / (2 * ℓ'))
      let tgt : Fin M := ⟨winIdx, by omega⟩
      ({ st with
          fetchedTabJ := tabJ, matchedBlocks := t, repFp := emptyFp,
          repRaw := ⟨st.rawWin, tgt, [], none, []⟩ },
        [], 2 * ℓ' + st.rawWin.length + tabJ.length + 4)
    recvStep := fun _ st _ => (st, 1)
  }
  let rStageWinJ : MPCRound M (PalMPCState M p) (PalMPCMsg M p) := {
    localStep := fun _ st =>
      let j' := st.curQuery.2 + st.matchedBlocks * M
      let winIdx := min (M - 1) (j' / (2 * ℓ'))
      let tgt : Fin M := ⟨winIdx, by omega⟩
      ({ st with fetchedWinI := st.repRaw.result, repRaw := ⟨st.rawWin, tgt, [], none, []⟩ },
        [], st.rawWin.length + st.repRaw.result.length + 4)
    recvStep := fun _ st _ => (st, 1)
  }
  let rFinish : MPCRound M (PalMPCState M p) (PalMPCMsg M p) := {
    localStep := fun _ st =>
      let winJ := st.repRaw.result
      let ans := modLcpFromData (2 * st.n) M ℓ' st.curQuery.1 st.curQuery.2
        st.fetchedTabI st.fetchedTabJ st.fetchedWinI winJ
      let st' := storeAns { st with
        fetchedTabI := [], fetchedTabJ := [], fetchedWinI := [],
        repFp := emptyFp, repRaw := emptyRaw } ans
      (st', [], 2 * ℓ' + M + 8)
    recvStep := fun _ st _ => (st, 1)
  }
  let repFpRs := [liftFp (repRound1 M (ZMod p)), liftFp (repRound2 M (ZMod p)),
    liftFp (repRound3 M (ZMod p))]
  let repRawRs := [liftRaw (repRound1 M ℕ), liftRaw (repRound2 M ℕ), liftRaw (repRound3 M ℕ)]
  -- Step 1: `stageI`
  set st1 := runMPCRounds [rStageI] st0
  have hS1 := localOnlyRound_spec
    (fun k (st : PalMPCState M p) =>
      { st with
        curQuery := loadQuery k st,
        repFp := ⟨st.modTab, ⟨(loadQuery k st).1 % M, Nat.mod_lt _ hM⟩, [], none, []⟩,
        repRaw := emptyRaw })
    (fun _ (st : PalMPCState M p) => st.modTab.length + 4) st0
    (Bm := 50 * ℓ' + 36) (Bw := 2 * ℓ' + 4)
    (fun k => by
      have h0 := hbase0 k; have hk := hst_inv k
      unfold palMPCStateWords; omega)
    (fun k => by
      have h0 := hbase0 k; have hk := hst_inv k
      unfold palMPCBaseWords at h0
      unfold palMPCStateWords palMPCBaseWords
      simp only [hk.2.2.2.1, length_modDecompTable, List.length_nil, emptyRaw,
        repStateWords_mk_init]
      omega)
    (fun k => by rw [(hst_inv k).2.2.2.1]; simp)
  -- Step 2: `repFpRs` for `tabI`
  set st2 := runMPCRounds repFpRs st1
  have hS2 := liftRep3_spec palMPCStateWords (fun s => palMPCBaseWords s + repStateWords s.repRaw)
    palMPCMsgWords PalMPCState.repFp (fun s rr => { s with repFp := rr })
    PalMPCMsg.repFpMsg projFp
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun s => by unfold palMPCStateWords; omega) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
    (modDecompTable p x S' M ℓ') (fun k => ⟨(loadQuery k (st0 k)).1 % M, Nat.mod_lt _ hM⟩)
    (10 * ℓ' + 15) hD_fp hM_2ℓ st1
    (fun k => by
      simp only [st1, runMPCRounds_cons, runMPCRounds_nil, MPCRound.step_apply, rStageI,
        (hst_inv k).2.2.2.1])
    (fun k => by
      have h0 := hbase0 k
      change palMPCBaseWords (st1 k) + repStateWords (st1 k).repRaw ≤ 10 * ℓ' + 15
      have hst1k : palMPCBaseWords (st1 k) = palMPCBaseWords (st0 k) := rfl
      have hraw1 : repStateWords (st1 k).repRaw = 2 := hempRaw_w
      omega)
  -- Step 3: `stageJ`
  set st3 := runMPCRounds [rStageJ] st2
  have hst2_fields : ∀ k, ∃ rr, st2 k = { st1 k with repFp := rr } ∧
      rr.result = modDecompTable p x S' M ℓ' ⟨(loadQuery k (st0 k)).1 % M, Nat.mod_lt _ hM⟩ :=
    hS2.1
  have hS3 := localOnlyRound_spec
    (fun _ (st : PalMPCState M p) =>
      { st with
        fetchedTabI := st.repFp.result,
        repFp := ⟨st.modTab, ⟨st.curQuery.2 % M, Nat.mod_lt _ hM⟩, [], none, []⟩ })
    (fun _ (st : PalMPCState M p) => st.modTab.length + st.repFp.result.length + 4) st2
    (Bm := 50 * ℓ' + 36) (Bw := 4 * ℓ' + 4)
    (fun k => (palMPCStateWords_runMPCRounds_le repFpRs st1 _ hS2.2.1 k).trans (by omega))
    (fun k => by
      obtain ⟨rr, hrr, hres⟩ := hst2_fields k
      have h0 := hbase0 k; have hk := hst_inv k
      unfold palMPCBaseWords at h0
      unfold palMPCStateWords palMPCBaseWords
      rw [hrr]
      simp only [hres, st1, runMPCRounds_cons, runMPCRounds_nil, MPCRound.step_apply, rStageI,
        hk.2.2.2.1, hk.2.2.2.2.1, length_modDecompTable, List.length_nil, emptyRaw,
        repStateWords_mk_init]
      omega)
    (fun k => by
      obtain ⟨rr, hrr, hres⟩ := hst2_fields k
      have hk := hst_inv k
      rw [hrr]
      simp only [hres, st1, runMPCRounds_cons, runMPCRounds_nil, MPCRound.step_apply, rStageI,
        hk.2.2.2.1, length_modDecompTable]
      omega)
  -- Step 4: `repFpRs` for `tabJ`
  set st4 := runMPCRounds repFpRs st3
  have hS4 := liftRep3_spec palMPCStateWords (fun s => palMPCBaseWords s + repStateWords s.repRaw)
    palMPCMsgWords PalMPCState.repFp (fun s rr => { s with repFp := rr })
    PalMPCMsg.repFpMsg projFp
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun s => by unfold palMPCStateWords; omega) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
    (modDecompTable p x S' M ℓ') (fun k => ⟨(loadQuery k (st0 k)).2 % M, Nat.mod_lt _ hM⟩)
    (12 * ℓ' + 15) hD_fp hM_2ℓ st3
    (fun k => by
      obtain ⟨rr, hrr, _⟩ := hst2_fields k
      simp only [st3, runMPCRounds_cons, runMPCRounds_nil, MPCRound.step_apply, rStageJ, hrr, st1,
        rStageI, (hst_inv k).2.2.2.1])
    (fun k => by
      obtain ⟨rr, hrr, hres⟩ := hst2_fields k
      have h0 := hbase0 k; have hk := hst_inv k
      change palMPCBaseWords (st3 k) + repStateWords (st3 k).repRaw ≤ 12 * ℓ' + 15
      unfold palMPCBaseWords at h0 ⊢
      simp only [st3, runMPCRounds_cons, runMPCRounds_nil, MPCRound.step_apply, rStageJ, hrr, hres,
        st1, rStageI, length_modDecompTable, hempRaw_w, hk.2.2.2.2.1]
      omega)
  -- Step 5: `stageWinI`
  set st5 := runMPCRounds [rStageWinI] st4
  have hst4_fields : ∀ k, ∃ rr, st4 k = { st3 k with repFp := rr } ∧
      rr.result = modDecompTable p x S' M ℓ' ⟨(loadQuery k (st0 k)).2 % M, Nat.mod_lt _ hM⟩ :=
    hS4.1
  set tStar : Fin M → ℕ := fun k =>
    scanMatchingBlocks (2 * S.length) M (loadQuery k (st0 k)).1 (loadQuery k (st0 k)).2
      (modDecompTable p x S' M ℓ' ⟨(loadQuery k (st0 k)).1 % M, Nat.mod_lt _ hM⟩)
      (modDecompTable p x S' M ℓ' ⟨(loadQuery k (st0 k)).2 % M, Nat.mod_lt _ hM⟩) (2 * ℓ') 0
  have hS5 := localOnlyRound_spec
    (fun _ (st : PalMPCState M p) =>
      let tabJ := st.repFp.result
      let t := scanMatchingBlocks (2 * st.n) M st.curQuery.1 st.curQuery.2 st.fetchedTabI tabJ
        (2 * ℓ') 0
      let i' := st.curQuery.1 + t * M
      let winIdx := min (M - 1) (i' / (2 * ℓ'))
      { st with
        fetchedTabJ := tabJ, matchedBlocks := t, repFp := emptyFp,
        repRaw := ⟨st.rawWin, ⟨winIdx, by omega⟩, [], none, []⟩ })
    (fun _ (st : PalMPCState M p) => 2 * ℓ' + st.rawWin.length + st.repFp.result.length + 4) st4
    (Bm := 50 * ℓ' + 36) (Bw := 8 * ℓ' + 4)
    (fun k => (palMPCStateWords_runMPCRounds_le repFpRs st3 _ hS4.2.1 k).trans (by omega))
    (fun k => by
      obtain ⟨rr4, hrr4, hres4⟩ := hst4_fields k
      obtain ⟨rr2, hrr2, hres2⟩ := hst2_fields k
      have h0 := hbase0 k; have hk := hst_inv k
      have hrw := length_rawWindow_le S' ℓ' k.val
      unfold palMPCBaseWords at h0
      unfold palMPCStateWords palMPCBaseWords
      rw [hrr4]
      simp only [hres4, st3, runMPCRounds_cons, runMPCRounds_nil, MPCRound.step_apply, rStageJ,
        hrr2, hres2, st1, rStageI, hk.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1, length_modDecompTable,
        List.length_nil, emptyFp, repStateWords_mk_init]
      omega)
    (fun k => by
      obtain ⟨rr4, hrr4, hres4⟩ := hst4_fields k
      obtain ⟨rr2, hrr2, _⟩ := hst2_fields k
      have hk := hst_inv k
      have hrw := length_rawWindow_le S' ℓ' k.val
      rw [hrr4]
      simp only [hres4, st3, runMPCRounds_cons, runMPCRounds_nil, MPCRound.step_apply, rStageJ,
        hrr2, st1, rStageI, hk.2.2.1, length_modDecompTable]
      omega)
  -- Step 6: `repRawRs` for `winI`
  set st6 := runMPCRounds repRawRs st5
  set qWinI : Fin M → Fin M := fun k =>
    ⟨min (M - 1) (((loadQuery k (st0 k)).1 + tStar k * M) / (2 * ℓ')), by omega⟩
  have hS6 := liftRep3_spec palMPCStateWords (fun s => palMPCBaseWords s + repStateWords s.repFp)
    palMPCMsgWords PalMPCState.repRaw (fun s rr => { s with repRaw := rr })
    PalMPCMsg.repRawMsg projRaw
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun s => by unfold palMPCStateWords; omega) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
    (fun k => rawWindow S' ℓ' k.val) qWinI (14 * ℓ' + 15) hD_raw hM_4ℓ st5
    (fun k => by
      obtain ⟨rr4, hrr4, hres4⟩ := hst4_fields k
      obtain ⟨rr2, hrr2, hres2⟩ := hst2_fields k
      have hk := hst_inv k
      change (st5 k).repRaw = _
      simp only [st5, runMPCRounds_cons, runMPCRounds_nil, MPCRound.step_apply, rStageWinI, hrr4,
        hres4, st3, rStageJ, hrr2, hres2, st1, rStageI, hk.1, hk.2.2.1, qWinI, tStar])
    (fun k => by
      obtain ⟨rr4, hrr4, hres4⟩ := hst4_fields k
      obtain ⟨rr2, hrr2, hres2⟩ := hst2_fields k
      have h0 := hbase0 k; have hk := hst_inv k
      change palMPCBaseWords (st5 k) + repStateWords (st5 k).repFp ≤ 14 * ℓ' + 15
      unfold palMPCBaseWords at h0 ⊢
      simp only [st5, runMPCRounds_cons, runMPCRounds_nil, MPCRound.step_apply, rStageWinI, hrr4,
        hres4, st3, rStageJ, hrr2, hres2, st1, rStageI, length_modDecompTable, hempFp_w,
        hk.2.2.2.2.1, hk.2.2.2.2.2.1]
      omega)
  -- Step 7: `stageWinJ`
  set st7 := runMPCRounds [rStageWinJ] st6
  have hst6_fields : ∀ k, ∃ rr, st6 k = { st5 k with repRaw := rr } ∧
      rr.result = rawWindow S' ℓ' (qWinI k).val :=
    hS6.1
  have hS7 := localOnlyRound_spec
    (fun _ (st : PalMPCState M p) =>
      let j' := st.curQuery.2 + st.matchedBlocks * M
      let winIdx := min (M - 1) (j' / (2 * ℓ'))
      { st with
        fetchedWinI := st.repRaw.result,
        repRaw := ⟨st.rawWin, ⟨winIdx, by omega⟩, [], none, []⟩ })
    (fun _ (st : PalMPCState M p) => st.rawWin.length + st.repRaw.result.length + 4) st6
    (Bm := 50 * ℓ' + 36) (Bw := 8 * ℓ' + 4)
    (fun k => (palMPCStateWords_runMPCRounds_le repRawRs st5 _ hS6.2.1 k).trans (by omega))
    (fun k => by
      obtain ⟨rr6, hrr6, hres6⟩ := hst6_fields k
      obtain ⟨rr4, hrr4, hres4⟩ := hst4_fields k
      obtain ⟨rr2, hrr2, hres2⟩ := hst2_fields k
      have h0 := hbase0 k; have hk := hst_inv k
      have hrw1 := length_rawWindow_le S' ℓ' k.val
      have hrw2 := length_rawWindow_le S' ℓ' (qWinI k).val
      unfold palMPCBaseWords at h0
      unfold palMPCStateWords palMPCBaseWords
      rw [hrr6]
      simp only [hres6, st5, runMPCRounds_cons, runMPCRounds_nil, MPCRound.step_apply, rStageWinI,
        hrr4, hres4, st3, rStageJ, hrr2, hres2, st1, rStageI, hk.2.2.1, hk.2.2.2.2.1,
        hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1, length_modDecompTable, List.length_nil, emptyFp,
        repStateWords_mk_init]
      omega)
    (fun k => by
      obtain ⟨rr6, hrr6, hres6⟩ := hst6_fields k
      obtain ⟨rr4, hrr4, _⟩ := hst4_fields k
      obtain ⟨rr2, hrr2, _⟩ := hst2_fields k
      have hk := hst_inv k
      have hrw1 := length_rawWindow_le S' ℓ' k.val
      have hrw2 := length_rawWindow_le S' ℓ' (qWinI k).val
      rw [hrr6]
      simp only [hres6, st5, runMPCRounds_cons, runMPCRounds_nil, MPCRound.step_apply, rStageWinI,
        hrr4, st3, rStageJ, hrr2, st1, rStageI, hk.2.2.1]
      omega)
  -- Step 8: `repRawRs` for `winJ`
  set st8 := runMPCRounds repRawRs st7
  set qWinJ : Fin M → Fin M := fun k =>
    ⟨min (M - 1) (((loadQuery k (st0 k)).2 + tStar k * M) / (2 * ℓ')), by omega⟩
  have hS8 := liftRep3_spec palMPCStateWords (fun s => palMPCBaseWords s + repStateWords s.repFp)
    palMPCMsgWords PalMPCState.repRaw (fun s rr => { s with repRaw := rr })
    PalMPCMsg.repRawMsg projRaw
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun s => by unfold palMPCStateWords; omega) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
    (fun k => rawWindow S' ℓ' k.val) qWinJ (18 * ℓ' + 15) hD_raw hM_4ℓ st7
    (fun k => by
      obtain ⟨rr6, hrr6, _⟩ := hst6_fields k
      obtain ⟨rr4, hrr4, hres4⟩ := hst4_fields k
      obtain ⟨rr2, hrr2, hres2⟩ := hst2_fields k
      have hk := hst_inv k
      change (st7 k).repRaw = _
      simp only [st7, runMPCRounds_cons, runMPCRounds_nil, MPCRound.step_apply, rStageWinJ, hrr6,
        st5, rStageWinI, hrr4, hres4, st3, rStageJ, hrr2, hres2, st1, rStageI, hk.1, hk.2.2.1,
        qWinJ, tStar])
    (fun k => by
      obtain ⟨rr6, hrr6, hres6⟩ := hst6_fields k
      obtain ⟨rr4, hrr4, hres4⟩ := hst4_fields k
      obtain ⟨rr2, hrr2, hres2⟩ := hst2_fields k
      have h0 := hbase0 k; have hk := hst_inv k
      have hrw2 := length_rawWindow_le S' ℓ' (qWinI k).val
      change palMPCBaseWords (st7 k) + repStateWords (st7 k).repFp ≤ 18 * ℓ' + 15
      unfold palMPCBaseWords at h0 ⊢
      simp only [st7, runMPCRounds_cons, runMPCRounds_nil, MPCRound.step_apply, rStageWinJ, hrr6,
        hres6, st5, rStageWinI, hrr4, hres4, st3, rStageJ, hrr2, hres2, st1, rStageI,
        length_modDecompTable, hempFp_w, hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1]
      omega)
  -- Step 9: `finishLcp`
  set st9 := runMPCRounds [rFinish] st8
  have hst8_fields : ∀ k, ∃ rr, st8 k = { st7 k with repRaw := rr } ∧
      rr.result = rawWindow S' ℓ' (qWinJ k).val :=
    hS8.1
  have hS9 := localOnlyRound_spec
    (fun _ (st : PalMPCState M p) =>
      let winJ := st.repRaw.result
      let ans := modLcpFromData (2 * st.n) M ℓ' st.curQuery.1 st.curQuery.2
        st.fetchedTabI st.fetchedTabJ st.fetchedWinI winJ
      storeAns
        { st with
          fetchedTabI := [], fetchedTabJ := [], fetchedWinI := [],
          repFp := emptyFp, repRaw := emptyRaw } ans)
    (fun _ (_ : PalMPCState M p) => 2 * ℓ' + M + 8) st8
    (Bm := 50 * ℓ' + 36) (Bw := 3 * ℓ' + 8)
    (fun k => (palMPCStateWords_runMPCRounds_le repRawRs st7 _ hS8.2.1 k).trans (by omega))
    (fun k => by
      obtain ⟨rr8, hrr8, _⟩ := hst8_fields k
      obtain ⟨rr6, hrr6, _⟩ := hst6_fields k
      obtain ⟨rr4, hrr4, _⟩ := hst4_fields k
      obtain ⟨rr2, hrr2, _⟩ := hst2_fields k
      have h0 := hbase0 k; have hk := hst_inv k
      dsimp only
      have hst_b := hstore_base
        { st8 k with
          fetchedTabI := [], fetchedTabJ := [], fetchedWinI := [],
          repFp := emptyFp, repRaw := emptyRaw }
        (modLcpFromData (2 * (st8 k).n) M ℓ' (st8 k).curQuery.1 (st8 k).curQuery.2
          (st8 k).fetchedTabI (st8 k).fetchedTabJ (st8 k).fetchedWinI (st8 k).repRaw.result)
      unfold palMPCStateWords
      rw [hst_b.2.1, hst_b.2.2, hempFp_w, hempRaw_w]
      have hclr : palMPCBaseWords
          { st8 k with
            fetchedTabI := [], fetchedTabJ := [], fetchedWinI := [],
            repFp := emptyFp, repRaw := emptyRaw } = palMPCBaseWords (st0 k) := by
        unfold palMPCBaseWords
        simp only [hrr8, st7, runMPCRounds_cons, runMPCRounds_nil, MPCRound.step_apply, rStageWinJ,
          hrr6, st5, rStageWinI, hrr4, st3, rStageJ, hrr2, st1, rStageI, hk.2.2.2.2.1,
          hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1]
      have hst_b1 := hst_b.1
      dsimp only at hst_b1 hclr
      omega)
    (fun _ => by omega)
  -- State transition + conditional exactness under `IsFixedLenCollisionFree`.
  have hfinal_eq : ∀ k : Fin M, ∃ ans : ℕ,
      runMPCRounds (mpcLcpSlotRounds M p ℓ' hM loadQuery storeAns) st0 k =
        storeAns { st0 k with
          curQuery := loadQuery k (st0 k),
          matchedBlocks := tStar k,
          fetchedTabI := [], fetchedTabJ := [], fetchedWinI := [],
          repFp := emptyFp, repRaw := emptyRaw } ans ∧
      (IsFixedLenCollisionFree p x S' M →
        ans = lcpAt S' (loadQuery k (st0 k)).1 (loadQuery k (st0 k)).2) := by
    intro k
    have hrun : runMPCRounds (mpcLcpSlotRounds M p ℓ' hM loadQuery storeAns) st0 = st9 := by
      unfold mpcLcpSlotRounds
      simp only [runMPCRounds_append]
      rfl
    rw [hrun]
    obtain ⟨rr8, hrr8, hres8⟩ := hst8_fields k
    obtain ⟨rr6, hrr6, hres6⟩ := hst6_fields k
    obtain ⟨rr4, hrr4, hres4⟩ := hst4_fields k
    obtain ⟨rr2, hrr2, hres2⟩ := hst2_fields k
    have hk := hst_inv k
    set qi := (loadQuery k (st0 k)).1
    set qj := (loadQuery k (st0 k)).2
    set ansVal := modLcpFromData (2 * S.length) M ℓ' qi qj
      (modDecompTable p x S' M ℓ' ⟨qi % M, Nat.mod_lt _ hM⟩)
      (modDecompTable p x S' M ℓ' ⟨qj % M, Nat.mod_lt _ hM⟩)
      (rawWindow S' ℓ' (qWinI k).val) (rawWindow S' ℓ' (qWinJ k).val)
    refine ⟨ansVal, ?_, ?_⟩
    · change storeAns
        { st8 k with
          fetchedTabI := [], fetchedTabJ := [], fetchedWinI := [],
          repFp := emptyFp, repRaw := emptyRaw }
        (modLcpFromData (2 * (st8 k).n) M ℓ' (st8 k).curQuery.1 (st8 k).curQuery.2
          (st8 k).fetchedTabI (st8 k).fetchedTabJ (st8 k).fetchedWinI (st8 k).repRaw.result) = _
      simp only [hrr8, hres8, st7, runMPCRounds_cons, runMPCRounds_nil, MPCRound.step_apply,
        rStageWinJ, hrr6, hres6, st5, rStageWinI, hrr4, hres4, st3, rStageJ, hrr2, hres2, st1,
        rStageI, hk.1, tStar, ansVal, qi, qj]
    · intro hcf
      have hqi_le : qi ≤ S'.length := by rw [hS'_len]; exact hk.2.2.2.2.2.2.2.2.2.2.2.1
      have hqj_le : qj ≤ S'.length := by rw [hS'_len]; exact hk.2.2.2.2.2.2.2.2.2.2.2.2
      have hscan := scanMatchingBlocks_spec (p := p) (x := x) (S' := S') (M := M) (ℓ' := ℓ')
        (i := qi) (j := qj) hM (by rw [hS'_len]; exact hcover) hqi_le hqj_le hcf
      have hscan1 : tStar k * M ≤ lcpAt S' qi qj := by
        simpa only [hS'_len, tStar, qi, qj] using hscan.1
      have hi'_le : qi + tStar k * M ≤ 2 * S.length := by
        have := lcpAt_le_sub_left S' qi qj; rw [hS'_len] at this; omega
      have hj'_le : qj + tStar k * M ≤ 2 * S.length := by
        have := lcpAt_le_sub_right S' qi qj; rw [hS'_len] at this; omega
      by_cases hdone : qi + tStar k * M = 2 * S.length ∨ qj + tStar k * M = 2 * S.length
      · unfold ansVal
        rw [modLcpFromData_of_end_reached _ _ _ _ _ _ _ _ _ hdone]
        change tStar k * M = lcpAt S' qi qj
        rcases hdone with h1 | h2
        · have := lcpAt_le_sub_left S' qi qj; rw [hS'_len] at this; omega
        · have := lcpAt_le_sub_right S' qi qj; rw [hS'_len] at this; omega
      · push Not at hdone
        have hi'_lt : (qi + tStar k * M) / (2 * ℓ') < M := by
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * ℓ')]
          have : 2 * S.length ≤ M * (2 * ℓ') := by nlinarith
          omega
        have hj'_lt : (qj + tStar k * M) / (2 * ℓ') < M := by
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * ℓ')]
          have : 2 * S.length ≤ M * (2 * ℓ') := by nlinarith
          omega
        have hqI : (qWinI k).val = (qi + tStar k * M) / (2 * ℓ') := by
          dsimp only [qWinI, qi] at hi'_lt ⊢; omega
        have hqJ : (qWinJ k).val = (qj + tStar k * M) / (2 * ℓ') := by
          dsimp only [qWinJ, qj] at hj'_lt ⊢; omega
        have ht_S' : tStar k = scanMatchingBlocks S'.length M qi qj
            (modDecompTable p x S' M ℓ' ⟨qi % M, Nat.mod_lt _ hM⟩)
            (modDecompTable p x S' M ℓ' ⟨qj % M, Nat.mod_lt _ hM⟩) (2 * ℓ') 0 := by
          rw [hS'_len]
        unfold ansVal
        rw [hqI, hqJ, ← hS'_len, ht_S']
        exact modLcpFromData_eq_lcpAt (p := p) (x := x) (S' := S') (M := M) (ℓ' := ℓ')
          (i := qi) (j := qj) hM hMℓ (by rw [hS'_len]; exact hcover) hqi_le hqj_le hcf
  -- Combine localMem and totalWork across all 9 appended segments.
  have hloc_all : maxLocalMemRounds palMPCStateWords palMPCMsgWords
      (mpcLcpSlotRounds M p ℓ' hM loadQuery storeAns) st0 ≤ 50 * ℓ' + 36 := by
    unfold mpcLcpSlotRounds
    repeat (apply maxLocalMemRounds_append_le)
    · exact hS1.2.1
    · exact hS2.2.1.trans (by omega)
    · exact hS3.2.1
    · exact hS4.2.1.trans (by omega)
    · exact hS5.2.1
    · exact hS6.2.1.trans (by omega)
    · exact hS7.2.1
    · exact hS8.2.1.trans (by omega)
    · exact hS9.2.1
  have hwrk_all : totalWorkRounds palMPCMsgWords
      (mpcLcpSlotRounds M p ℓ' hM loadQuery storeAns) st0 ≤ M * (360 * ℓ' + 150) := by
    unfold mpcLcpSlotRounds
    simp only [totalWorkRounds_append, runMPCRounds_append]
    change totalWorkRounds palMPCMsgWords [rStageI] st0 +
      totalWorkRounds palMPCMsgWords repFpRs st1 +
      totalWorkRounds palMPCMsgWords [rStageJ] st2 +
      totalWorkRounds palMPCMsgWords repFpRs st3 +
      totalWorkRounds palMPCMsgWords [rStageWinI] st4 +
      totalWorkRounds palMPCMsgWords repRawRs st5 +
      totalWorkRounds palMPCMsgWords [rStageWinJ] st6 +
      totalWorkRounds palMPCMsgWords repRawRs st7 +
      totalWorkRounds palMPCMsgWords [rFinish] st8 ≤ M * (360 * ℓ' + 150)
    have w1 : totalWorkRounds palMPCMsgWords [rStageI] st0 ≤ M * (2 * ℓ' + 4 + 1) := hS1.2.2
    have w2 : totalWorkRounds palMPCMsgWords repFpRs st1 ≤ M * (25 * (2 * ℓ') + 24) := hS2.2.2
    have w3 : totalWorkRounds palMPCMsgWords [rStageJ] st2 ≤ M * (4 * ℓ' + 4 + 1) := hS3.2.2
    have w4 : totalWorkRounds palMPCMsgWords repFpRs st3 ≤ M * (25 * (2 * ℓ') + 24) := hS4.2.2
    have w5 : totalWorkRounds palMPCMsgWords [rStageWinI] st4 ≤ M * (8 * ℓ' + 4 + 1) := hS5.2.2
    have w6 : totalWorkRounds palMPCMsgWords repRawRs st5 ≤ M * (25 * (4 * ℓ') + 24) := hS6.2.2
    have w7 : totalWorkRounds palMPCMsgWords [rStageWinJ] st6 ≤ M * (8 * ℓ' + 4 + 1) := hS7.2.2
    have w8 : totalWorkRounds palMPCMsgWords repRawRs st7 ≤ M * (25 * (4 * ℓ') + 24) := hS8.2.2
    have w9 : totalWorkRounds palMPCMsgWords [rFinish] st8 ≤ M * (3 * ℓ' + 8 + 1) := hS9.2.2
    have hsum_coef :
        M * (2 * ℓ' + 4 + 1) + M * (25 * (2 * ℓ') + 24) + M * (4 * ℓ' + 4 + 1) +
        M * (25 * (2 * ℓ') + 24) + M * (8 * ℓ' + 4 + 1) + M * (25 * (4 * ℓ') + 24) +
        M * (8 * ℓ' + 4 + 1) + M * (25 * (4 * ℓ') + 24) + M * (3 * ℓ' + 8 + 1) ≤
        M * (360 * ℓ' + 150) := by
      have : M * (2 * ℓ' + 4 + 1) + M * (25 * (2 * ℓ') + 24) + M * (4 * ℓ' + 4 + 1) +
          M * (25 * (2 * ℓ') + 24) + M * (8 * ℓ' + 4 + 1) + M * (25 * (4 * ℓ') + 24) +
          M * (8 * ℓ' + 4 + 1) + M * (25 * (4 * ℓ') + 24) + M * (3 * ℓ' + 8 + 1) =
          M * (325 * ℓ' + 125) := by ring
      rw [this]
      exact Nat.mul_le_mul_left M (by omega)
    omega
  exact ⟨hfinal_eq, hloc_all, hwrk_all⟩

end Papers.arxiv_2511_13014
