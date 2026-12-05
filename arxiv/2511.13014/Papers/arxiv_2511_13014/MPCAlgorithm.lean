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

public import Papers.arxiv_2511_13014.MPCLcpSlot
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Optimal Constant-Round MPC Algorithm for All Maximal Palindromes (Theorem 3.6)

Constructs the concrete `O(1)`-round `RandomizedMPCProtocol` (`mpcMaximalPalindromes`) and proves
Theorem 3.6 (`the:main`) of Solon P. Pissis, *Maximal Palindromes in MPC: Simple and Optimal*
(`arXiv:2511.13014`).

## Protocol overview (`53` rounds when `4ℓ' < n`, `1` round when `n ≤ 4ℓ'`)

1. **Round 1 (`mpcBuildModDecompRound`)**: each machine `k` computes via rolling Karp–Rabin
   fingerprints (Fact 2.3) all `2ℓ'` length-`M` fingerprints starting in `[k · 2ℓ', (k+1) · 2ℓ')`
   of `S' = S · S^R` and routes each `(pos, hash)` to machine `pos % M`, building the modular
   decomposition `modDecompTable`.
2. **Rounds 2–52 (`3` calls to `mpcLcpSlotRounds`, `17` rounds each)**: answers Phase-1 LCP
   query 0, Phase-1 LCP query 1, and Phase-2 Case-A LCP query 0 for every interior block machine
   in parallel, each slot invoking `mpcDataReplication` `4` times (two fingerprint tables and two
   raw windows of `S'`).
3. **Round 53 (`mpcFinalRound`)**: each machine runs local Manacher / Lemma 3.2 assembly to
   output exact `(center, radius)` pairs for all centers it owns.

## Main definitions

* `Papers.arxiv_2511_13014.mpcFinalRound`, `collectRadiiMPC`: final assembly round and global
  output collector.
* `Papers.arxiv_2511_13014.mpcPalindromesForKey`, `mpcMaximalPalindromes`: concrete
  deterministic and randomized MPC protocols.

## Main results

* `Papers.arxiv_2511_13014.mpcPalindromesForKey_spec`: unconditional round, local-memory,
  total-memory, and total-time bounds for every key `x`, plus deterministic exactness when `x` is
  length-`M`-collision-free on `S' = S · S^R`.
* `Papers.arxiv_2511_13014.theorem_main_mpc`: **Theorem 3.6 (`the:main`)**.
* `Papers.arxiv_2511_13014.longestPalindrome_length_eq_max_radii`: extracting the Longest
  Palindromic Substring (LPS) length from the maximal palindrome radii.
-/

public section

namespace Papers.arxiv_2511_13014

open Cslib.Algorithms.Lean.Palindrome

/-! ### Part 1: Final Assembly Round and Full MPC Protocol -/

/-- Final local assembly round of `mpcMaximalPalindromes` (handles both `n ≤ 4ℓ'` on machine `0`
and `4ℓ' < n` across all boundary and interior block machines). -/
def mpcFinalRound (M p n ℓ' : ℕ) : MPCRound M (PalMPCState M p) (PalMPCMsg M p) where
  localStep k st :=
    if n ≤ 4 * ℓ' then
      if k.val = 0 then
        let rad := manacher st.superblock.toArray
        let out := (List.range (2 * n + 1)).map fun c => (c, rad.getD c 0)
        ({ st with outRadii := out }, [], manacherSteps st.superblock.toArray + 2 * n + 2)
      else (st, [], 1)
    else
      let q := n / ℓ'
      let F := st.superblock.toArray
      if k.val = 0 then
        let rad := manacher F
        let out := (List.range (4 * ℓ' + 1)).map fun c => (c, rad.getD c 0)
        ({ st with outRadii := out }, [], manacherSteps F + 4 * ℓ' + 2)
      else if k.val = q - 2 then
        let rad := manacher F
        let i0 := n - 4 * ℓ'
        let out := (List.range (4 * ℓ' + 1)).map fun t =>
          let c := 2 * n - 4 * ℓ' + t
          (c, rad.getD (c - 2 * i0) 0)
        ({ st with outRadii := out }, [], manacherSteps F + 4 * ℓ' + 2)
      else if k.val ≤ q - 3 then
        let i_k := superblockStart n ℓ' k.val
        let out := ((List.range (2 * ℓ')).map fun t => 2 * i_k + 2 * ℓ' + 1 + t).map fun c =>
          (c, blockRadiusFromAnswers F n i_k ℓ' st.ans1 st.ans2 c)
        ({ st with outRadii := out }, [], computeBlockWork F ℓ')
      else (st, [], 1)
  recvStep := fun _ st _ => (st, 1)

/-- Collect the global radius function `ℕ → ℕ` from terminal MPC machine states. -/
def collectRadiiMPC (M p n ℓ' : ℕ) (hM : 0 < M) (st : Fin M → PalMPCState M p) (c : ℕ) : ℕ :=
  if n ≤ 4 * ℓ' then
    match (st ⟨0, hM⟩).outRadii.find? fun u => u.1 == c with
    | some (_, r) => r
    | none => 0
  else
    let owner := min (M - 1) (centerOwner n ℓ' c)
    match (st ⟨owner, by omega⟩).outRadii.find? fun u => u.1 == c with
    | some (_, r) => r
    | none => 0

/-- Deterministic MPC protocol for a fixed prime `p` and invertible KR key `x : (ZMod p)ˣ`.
Uses `1` round when `n ≤ 4ℓ'` and `53` constant rounds (`1 + 3 * 17 + 1`) when `4ℓ' < n`. -/
def mpcPalindromesForKey (M n ℓ' p : ℕ) (hM : 0 < M) (x : (ZMod p)ˣ) :
    MPCProtocol M (List ℕ) (ℕ → ℕ) (PalMPCState M p) (PalMPCMsg M p) :=
  let emptyFp : RepState M (ZMod p) := ⟨[], ⟨0, hM⟩, [], none, []⟩
  let emptyRaw : RepState M ℕ := ⟨[], ⟨0, hM⟩, [], none, []⟩
  let q := n / ℓ'
  let loadP1 (idx : ℕ) : Fin M → PalMPCState M p → ℕ × ℕ := fun k st =>
    if 1 ≤ k.val ∧ k.val ≤ q - 3 then
      (phase1LcpQueries st.superblock.toArray n (superblockStart n ℓ' k.val) ℓ').getD idx (0, 0)
    else (0, 0)
  let loadP2 : Fin M → PalMPCState M p → ℕ × ℕ := fun k st =>
    if 1 ≤ k.val ∧ k.val ≤ q - 3 then
      (phase2LcpQueries st.superblock.toArray n (superblockStart n ℓ' k.val) ℓ'
        st.ans1).getD 0 (0, 0)
    else (0, 0)
  {
    stateWords := palMPCStateWords
    msgWords := palMPCMsgWords
    init := fun S k =>
      if n ≤ 4 * ℓ' then
        ⟨n, if k.val = 0 then S else [], [], [], (0, 0), [], [], 0, [], [], [],
          emptyFp, emptyRaw, []⟩
      else
        let i_k := superblockStart n ℓ' k.val
        ⟨n, S.extract i_k (i_k + 4 * ℓ'), rawWindow (doubled S) ℓ' k.val, [], (0, 0),
          [], [], 0, [], [], [], emptyFp, emptyRaw, []⟩
    rounds :=
      if n ≤ 4 * ℓ' then
        [mpcFinalRound M p n ℓ']
      else
        [mpcBuildModDecompRound M p ℓ' hM x] ++
        mpcLcpSlotRounds M p ℓ' hM (loadP1 0) (fun st ans => { st with ans1 := [ans] }) ++
        mpcLcpSlotRounds M p ℓ' hM (loadP1 1)
          (fun st ans => { st with ans1 := st.ans1 ++ [ans] }) ++
        mpcLcpSlotRounds M p ℓ' hM loadP2 (fun st ans => { st with ans2 := [ans] }) ++
        [mpcFinalRound M p n ℓ']
    collect := collectRadiiMPC M p n ℓ' hM
  }

/-- Full concrete randomized MPC protocol for Theorem 3.6 (`the:main`). -/
noncomputable def mpcMaximalPalindromes (M n ℓ' p : ℕ) [Fact p.Prime] (hM : 0 < M) :
    RandomizedMPCProtocol M (ZMod p)ˣ (List ℕ) (ℕ → ℕ) (PalMPCState M p) (PalMPCMsg M p) where
  seedDist := Cslib.Probability.PMF.uniformOfFintype (ZMod p)ˣ
  protocol x := mpcPalindromesForKey M n ℓ' p hM x

/-! ### Part 2: Deterministic Specification and Proof of Theorem 3.6 (`the:main`) -/

/-- Helper: lookup `c` in `l.map fun u => (u, f u)` when `c ∈ l`. -/
private theorem find?_map_pair_mpc {f : ℕ → ℕ} {l : List ℕ} {c : ℕ} (hc : c ∈ l) :
    ((l.map fun u => (u, f u)).find? fun p => p.1 == c) = some (c, f c) := by
  induction l with
  | nil => simp at hc
  | cons a tl ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases ha : a = c
    · subst ha; simp
    · simp only [beq_eq_false_iff_ne.mpr ha]
      rcases List.mem_cons.mp hc with rfl | htl
      · exact absurd rfl ha
      · exact ih htl

/-- Helper: `getD` on a list of valid query pairs stays within `[0, 2 * n]`. -/
private theorem getD_query_valid {n : ℕ} {qs : List (ℕ × ℕ)} (idx : ℕ)
    (hvalid : ∀ q ∈ qs, q.1 ≤ 2 * n ∧ q.2 ≤ 2 * n) :
    (qs.getD idx (0, 0)).1 ≤ 2 * n ∧ (qs.getD idx (0, 0)).2 ≤ 2 * n := by
  rw [List.getD_eq_getElem?_getD]
  cases h : qs[idx]? with
  | none => simp
  | some q =>
    simp only [Option.getD_some]
    exact hvalid q (List.mem_of_getElem? h)

/-- Shared specification predicate for `mpcPalindromesForKey`. -/
private abbrev mpcPalSpec (M n ℓ' p : ℕ) (hM : 0 < M) (x : (ZMod p)ˣ) (S : List ℕ) : Prop :=
  let P := mpcPalindromesForKey M n ℓ' p hM x
  P.numRounds ≤ 53 ∧
  P.maxLocalMem S ≤ 50 * ℓ' + 36 ∧
  P.maxTotalMem S ≤ M * (50 * ℓ' + 36) ∧
  P.totalTime S ≤ M * (1160 * ℓ' + 500) ∧
  (IsFixedLenCollisionFree p (x : ZMod p) (doubled S) M → P.eval S = radius S)

/-- Small-string branch (`n ≤ 4ℓ'`) of `mpcPalindromesForKey_spec`. -/
private theorem mpcPalindromesForKey_spec_small {M n ℓ' p : ℕ} (hM : 0 < M)
    (x : (ZMod p)ˣ) {S : List ℕ} (hSn : S.length = n) (hsmall : n ≤ 4 * ℓ') :
    mpcPalSpec M n ℓ' p hM x S := by
  dsimp only [mpcPalSpec]
  set P := mpcPalindromesForKey M n ℓ' p hM x
  set emptyFp : RepState M (ZMod p) := ⟨[], ⟨0, hM⟩, [], none, []⟩
  set emptyRaw : RepState M ℕ := ⟨[], ⟨0, hM⟩, [], none, []⟩
  set st0 : Fin M → PalMPCState M p := fun k =>
    if k.val = 0 then ⟨n, S, [], [], (0, 0), [], [], 0, [], [], [], emptyFp, emptyRaw, []⟩
    else ⟨n, [], [], [], (0, 0), [], [], 0, [], [], [], emptyFp, emptyRaw, []⟩
  set rFin := mpcFinalRound M p n ℓ'
  have hinit_eq : P.init S = st0 := by
    funext k
    unfold P mpcPalindromesForKey
    simp only [hsmall, ↓reduceIte, st0, emptyFp, emptyRaw]
    split_ifs <;> rfl
  have hrounds_eq : P.rounds = [rFin] := by
    unfold P mpcPalindromesForKey; simp only [hsmall, ↓reduceIte, rFin]
  have hsw_eq : P.stateWords = palMPCStateWords := rfl
  have hmw_eq : P.msgWords = palMPCMsgWords := rfl
  have hrounds : P.numRounds ≤ 53 := by
    rw [MPCProtocol.numRounds_eq, hrounds_eq]; simp
  have hno_msg : ∀ k : Fin M,
      rFin.sentWords palMPCMsgWords st0 k = 0 ∧ rFin.recvWords palMPCMsgWords st0 k = 0 := by
    intro k
    have hout : ∀ z : Fin M, rFin.outgoing st0 z = [] := fun z => by
      rw [MPCRound.outgoing_eq]
      unfold rFin mpcFinalRound
      simp only [hsmall, ↓reduceIte]
      split_ifs <;> rfl
    refine ⟨by rw [MPCRound.sentWords_eq_sum, hout k]; rfl, ?_⟩
    rw [MPCRound.recvWords_eq_sum, MPCRound.inbox_eq_nil_of_outgoing_nil hout]
    rfl
  have hst0_w : ∀ k : Fin M, palMPCStateWords (st0 k) ≤ 4 * ℓ' + 14 := fun k => by
    unfold st0
    rw [palMPCStateWords_eq, palMPCBaseWords_eq]
    split_ifs <;>
      simp only [List.length_nil, hSn, emptyFp, emptyRaw, repStateWords_mk_init] <;> omega
  have hstep_w : ∀ k : Fin M, palMPCStateWords (rFin.step st0 k) ≤ 50 * ℓ' + 36 := fun k => by
    rw [MPCRound.step_apply]
    unfold rFin mpcFinalRound
    simp only [hsmall, ↓reduceIte]
    split_ifs with hk0
    · unfold st0
      rw [palMPCStateWords_eq, palMPCBaseWords_eq]
      simp only [hk0, ↓reduceIte, List.length_map, List.length_range, List.length_nil, hSn,
        emptyFp, emptyRaw, repStateWords_mk_init]
      omega
    · exact (hst0_w k).trans (by omega)
  have hloc : P.maxLocalMem S ≤ 50 * ℓ' + 36 := by
    rw [MPCProtocol.maxLocalMem_eq, hinit_eq, hrounds_eq, hsw_eq, hmw_eq]
    refine maxLocalMemRounds_cons_le _ _ _ _ _ (fun k => ?_)
      (maxLocalMemRounds_nil_le _ _ _ fun k => hstep_w k)
    have h1 := hst0_w k
    have h2 := hstep_w k
    have hmid : (rFin.localStep k (st0 k)).1 = rFin.step st0 k := rfl
    exact MPCRound.localMem_le (by omega) (by rw [hmid]; omega) h2
      (by rw [(hno_msg k).1]; exact Nat.zero_le _)
      (by rw [(hno_msg k).2]; exact Nat.zero_le _)
  have htotM : P.maxTotalMem S ≤ M * (50 * ℓ' + 36) :=
    maxTotalMemRounds_le_mul_maxLocalMemRounds _ _ _ _ hloc
  have htotT : P.totalTime S ≤ M * (1160 * ℓ' + 500) := by
    rw [MPCProtocol.totalTime_eq, hinit_eq, hrounds_eq, hsw_eq, hmw_eq]
    simp only [totalWorkRounds_cons, totalWorkRounds_nil, add_zero]
    have h1 : ∑ k : Fin M, palMPCStateWords (st0 k) ≤ M * (4 * ℓ' + 14) := by
      calc
        ∑ k : Fin M, palMPCStateWords (st0 k) ≤ ∑ _k : Fin M, (4 * ℓ' + 14) :=
          Finset.sum_le_sum fun k _ => hst0_w k
        _ = M * (4 * ℓ' + 14) := by simp
    have h2 : ∑ k : Fin M, rFin.localWork palMPCMsgWords st0 k ≤ M * (20 * ℓ' + 5) := by
      calc
        _ ≤ ∑ _k : Fin M, (20 * ℓ' + 5) := Finset.sum_le_sum fun k _ => by
          rw [MPCRound.localWork_eq, (hno_msg k).1, (hno_msg k).2]
          unfold rFin mpcFinalRound
          simp only [hsmall, ↓reduceIte]
          split_ifs with hk0
          · dsimp only [st0]
            simp only [hk0, ↓reduceIte]
            have hms := manacherSteps_le S.toArray
            simp only [List.size_toArray, hSn] at hms
            omega
          · dsimp only
            omega
        _ = M * (20 * ℓ' + 5) := by simp
    have hsum_coef : M * (4 * ℓ' + 14) + M * (20 * ℓ' + 5) ≤ M * (1160 * ℓ' + 500) := by
      have : M * (4 * ℓ' + 14) + M * (20 * ℓ' + 5) = M * (24 * ℓ' + 19) := by ring
      rw [this]; exact Nat.mul_le_mul_left M (by omega)
    omega
  refine ⟨hrounds, hloc, htotM, htotT, fun _ => ?_⟩
  funext c
  rw [MPCProtocol.eval_eq, hinit_eq, hrounds_eq]
  unfold P mpcPalindromesForKey collectRadiiMPC
  simp only [runMPCRounds_cons, runMPCRounds_nil, MPCRound.step_apply, rFin, mpcFinalRound,
    hsmall, ↓reduceIte, st0]
  by_cases hc : c ≤ 2 * n
  · rw [find?_map_pair_mpc (List.mem_range.mpr (by omega)), getD_manacher]
  · have hnone : (((List.range (2 * n + 1)).map fun u =>
        (u, (manacher S.toArray).getD u 0)).find? fun p => p.1 == c) = none := by
      rw [List.find?_eq_none]
      intro q hq
      rw [List.mem_map] at hq
      obtain ⟨u, hu, rfl⟩ := hq
      rw [List.mem_range] at hu
      dsimp only
      simp only [beq_iff_eq]
      omega
    rw [hnone, radius_eq_zero_of_length_lt (by omega)]

/-- Large-string branch (`4ℓ' < n`) of `mpcPalindromesForKey_spec`. -/
private theorem mpcPalindromesForKey_spec_large {M n ℓ' p : ℕ} (hM : 0 < M) (hMℓ : M ≤ ℓ')
    (x : (ZMod p)ˣ) {S : List ℕ} (hSn : S.length = n) (hℓ : 1 ≤ ℓ')
    (hMℓ_cov : n ≤ M * ℓ') (hsmall : ¬ n ≤ 4 * ℓ') :
    mpcPalSpec M n ℓ' p hM x S := by
  dsimp only [mpcPalSpec]
  set P := mpcPalindromesForKey M n ℓ' p hM x
  have hrounds : P.numRounds ≤ 53 := by
    rw [MPCProtocol.numRounds_eq]
    unfold P mpcPalindromesForKey
    dsimp only
    simp only [hsmall, ↓reduceIte, List.length_append, List.length_singleton,
      length_mpcLcpSlotRounds]
    omega
  have h4 : 4 * ℓ' < n := by omega
  have hcover : 2 * S.length ≤ 2 * M * ℓ' := by rw [hSn]; nlinarith
  set emptyFp : RepState M (ZMod p) := ⟨[], ⟨0, hM⟩, [], none, []⟩
  set emptyRaw : RepState M ℕ := ⟨[], ⟨0, hM⟩, [], none, []⟩
  have hempFp_w : repStateWords emptyFp = 2 := by simp [emptyFp]
  have hempRaw_w : repStateWords emptyRaw = 2 := by simp [emptyRaw]
  set st0 : Fin M → PalMPCState M p := fun k =>
    ⟨n, S.extract (superblockStart n ℓ' k.val) (superblockStart n ℓ' k.val + 4 * ℓ'),
      rawWindow (doubled S) ℓ' k.val, [], (0, 0), [], [], 0, [], [], [],
      emptyFp, emptyRaw, []⟩
  have hinit_eq : P.init S = st0 := by
    funext k; unfold P mpcPalindromesForKey; simp only [hsmall, ↓reduceIte, st0, emptyFp, emptyRaw]
  have hst0_eq : ∀ k : Fin M, st0 k =
      ⟨n, S.extract (superblockStart n ℓ' k.val) (superblockStart n ℓ' k.val + 4 * ℓ'),
        rawWindow (doubled S) ℓ' k.val, [], (0, 0), [], [], 0, [], [], [],
        emptyFp, emptyRaw, []⟩ := fun _ => rfl
  have hsb_len : ∀ k : Fin M, (st0 k).superblock.length = 4 * ℓ' := fun k => by
    rw [hst0_eq k]
    exact length_extract_add (by rw [hSn]; exact superblockStart_add_le h4)
  have hst0_w : ∀ k : Fin M, palMPCStateWords (st0 k) ≤ 10 * ℓ' + 16 := fun k => by
    rw [hst0_eq k, palMPCStateWords_eq, palMPCBaseWords_eq]
    have h1 := length_extract_add (S := S) (i := superblockStart n ℓ' k.val) (m := 4 * ℓ')
      (by rw [hSn]; exact superblockStart_add_le h4)
    have h2 := length_rawWindow_le (doubled S) ℓ' k.val
    simp only [h1, List.length_nil, emptyFp, emptyRaw, repStateWords_mk_init]
    omega
  -- Round 1: build modular decomposition.
  set rMod := mpcBuildModDecompRound M p ℓ' hM x
  set st1 := runMPCRounds [rMod] st0
  have hR1 := mpcBuildModDecompRound_spec hM hMℓ x S st0
    (fun k => by rw [hst0_eq k]) hst0_w
  have hst1_eq : ∀ k : Fin M, st1 k =
      { st0 k with modTab := modDecompTable p (x : ZMod p) (doubled S) M ℓ' k } := hR1.1
  -- Define the 3 query loaders and state updaters.
  set q := n / ℓ'
  set loadP1 : ℕ → Fin M → PalMPCState M p → ℕ × ℕ := fun idx k st =>
    if 1 ≤ k.val ∧ k.val ≤ q - 3 then
      (phase1LcpQueries st.superblock.toArray n (superblockStart n ℓ' k.val) ℓ').getD idx (0, 0)
    else (0, 0)
  set loadP2 : Fin M → PalMPCState M p → ℕ × ℕ := fun k st =>
    if 1 ≤ k.val ∧ k.val ≤ q - 3 then
      (phase2LcpQueries st.superblock.toArray n (superblockStart n ℓ' k.val) ℓ'
        st.ans1).getD 0 (0, 0)
    else (0, 0)
  set rsSlot1 := mpcLcpSlotRounds M p ℓ' hM (loadP1 0) (fun st ans => { st with ans1 := [ans] })
  set rsSlot2 := mpcLcpSlotRounds M p ℓ' hM (loadP1 1)
    (fun st ans => { st with ans1 := st.ans1 ++ [ans] })
  set rsSlot3 := mpcLcpSlotRounds M p ℓ' hM loadP2 (fun st ans => { st with ans2 := [ans] })
  set rFin := mpcFinalRound M p n ℓ'
  have hrounds_eq : P.rounds = [rMod] ++ rsSlot1 ++ rsSlot2 ++ rsSlot3 ++ [rFin] := by
    unfold P mpcPalindromesForKey
    simp only [hsmall, ↓reduceIte, rMod, rsSlot1, rsSlot2, rsSlot3, rFin, List.append_assoc]
    rfl
  -- Slot 1 (Phase-1 query 0).
  set st2 := runMPCRounds rsSlot1 st1
  have hSlot1 := mpcLcpSlotRounds_spec hM hMℓ hcover (loadP1 0)
    (fun st ans => { st with ans1 := [ans] })
    (fun s ans => ⟨by rw [palMPCBaseWords_eq, palMPCBaseWords_eq]; simp; omega, rfl, rfl⟩) st1
    (fun k => by
      rw [hst1_eq k, hst0_eq k]
      refine ⟨hSn.symm, by
        dsimp only
        have := length_extract_add (S := S) (i := superblockStart n ℓ' k.val) (m := 4 * ℓ')
          (by rw [hSn]; exact superblockStart_add_le h4)
        omega, rfl, rfl, rfl, rfl, rfl, by simp, rfl, by simp [hempFp_w], by simp [hempRaw_w],
        ?_, ?_⟩
      · dsimp only [loadP1]
        split_ifs
        · rw [hSn]; exact (getD_query_valid 0 fun _ hq =>
            phase1LcpQueries_valid (superblockStart_add_le h4) hq).1
        · omega
      · dsimp only [loadP1]
        split_ifs
        · rw [hSn]; exact (getD_query_valid 0 fun _ hq =>
            phase1LcpQueries_valid (superblockStart_add_le h4) hq).2
        · omega)
  have hst2_eq : ∀ k : Fin M, ∃ a0 : ℕ,
      st2 k =
        { st1 k with
          curQuery := loadP1 0 k (st1 k),
          matchedBlocks := scanMatchingBlocks (2 * S.length) M
            (loadP1 0 k (st1 k)).1 (loadP1 0 k (st1 k)).2
            (modDecompTable p (x : ZMod p) (doubled S) M ℓ' ⟨(loadP1 0 k (st1 k)).1 % M,
              Nat.mod_lt _ hM⟩)
            (modDecompTable p (x : ZMod p) (doubled S) M ℓ' ⟨(loadP1 0 k (st1 k)).2 % M,
              Nat.mod_lt _ hM⟩)
            (2 * ℓ') 0,
          fetchedTabI := [], fetchedTabJ := [], fetchedWinI := [],
          repFp := emptyFp, repRaw := emptyRaw, ans1 := [a0] } ∧
      (IsFixedLenCollisionFree p (x : ZMod p) (doubled S) M →
        a0 = lcpAt (doubled S) (loadP1 0 k (st1 k)).1 (loadP1 0 k (st1 k)).2) := hSlot1.1
  -- Slot 2 (Phase-1 query 1).
  set st3 := runMPCRounds rsSlot2 st2
  have hSlot2 := mpcLcpSlotRounds_spec hM hMℓ hcover (loadP1 1)
    (fun st ans => { st with ans1 := st.ans1 ++ [ans] })
    (fun s ans => ⟨by rw [palMPCBaseWords_eq, palMPCBaseWords_eq]; simp; omega, rfl, rfl⟩) st2
    (fun k => by
      obtain ⟨a0, ha0_eq, _⟩ := hst2_eq k
      rw [ha0_eq, hst1_eq k, hst0_eq k]
      refine ⟨hSn.symm, by
        dsimp only
        have := length_extract_add (S := S) (i := superblockStart n ℓ' k.val) (m := 4 * ℓ')
          (by rw [hSn]; exact superblockStart_add_le h4)
        omega, rfl, rfl, rfl, rfl, rfl, by simp, rfl, by simp [hempFp_w], by simp [hempRaw_w],
        ?_, ?_⟩
      · dsimp only [loadP1]
        split_ifs
        · rw [hSn]; exact (getD_query_valid 1 fun _ hq =>
            phase1LcpQueries_valid (superblockStart_add_le h4) hq).1
        · omega
      · dsimp only [loadP1]
        split_ifs
        · rw [hSn]; exact (getD_query_valid 1 fun _ hq =>
            phase1LcpQueries_valid (superblockStart_add_le h4) hq).2
        · omega)
  have hst3_eq : ∀ k : Fin M, ∃ a1 : ℕ,
      st3 k =
        { st2 k with
          curQuery := loadP1 1 k (st2 k),
          matchedBlocks := scanMatchingBlocks (2 * S.length) M
            (loadP1 1 k (st2 k)).1 (loadP1 1 k (st2 k)).2
            (modDecompTable p (x : ZMod p) (doubled S) M ℓ' ⟨(loadP1 1 k (st2 k)).1 % M,
              Nat.mod_lt _ hM⟩)
            (modDecompTable p (x : ZMod p) (doubled S) M ℓ' ⟨(loadP1 1 k (st2 k)).2 % M,
              Nat.mod_lt _ hM⟩)
            (2 * ℓ') 0,
          fetchedTabI := [], fetchedTabJ := [], fetchedWinI := [],
          repFp := emptyFp, repRaw := emptyRaw, ans1 := (st2 k).ans1 ++ [a1] } ∧
      (IsFixedLenCollisionFree p (x : ZMod p) (doubled S) M →
        a1 = lcpAt (doubled S) (loadP1 1 k (st2 k)).1 (loadP1 1 k (st2 k)).2) := hSlot2.1
  -- Slot 3 (Phase-2 Case-A query 0).
  set st4 := runMPCRounds rsSlot3 st3
  have hSlot3 := mpcLcpSlotRounds_spec hM hMℓ hcover loadP2
    (fun st ans => { st with ans2 := [ans] })
    (fun s ans => ⟨by rw [palMPCBaseWords_eq, palMPCBaseWords_eq]; simp; omega, rfl, rfl⟩) st3
    (fun k => by
      obtain ⟨a1, ha1_eq, _⟩ := hst3_eq k
      obtain ⟨a0, ha0_eq, _⟩ := hst2_eq k
      rw [ha1_eq, ha0_eq, hst1_eq k, hst0_eq k]
      refine ⟨hSn.symm, by
        dsimp only
        have := length_extract_add (S := S) (i := superblockStart n ℓ' k.val) (m := 4 * ℓ')
          (by rw [hSn]; exact superblockStart_add_le h4)
        omega, rfl, rfl, rfl, rfl, rfl, by simp, rfl, by simp [hempFp_w], by simp [hempRaw_w],
        ?_, ?_⟩
      · dsimp only [loadP2]
        split_ifs
        · rw [hSn]; exact (getD_query_valid 0 fun _ hq =>
            phase2LcpQueries_valid (superblockStart_add_le h4) hq).1
        · omega
      · dsimp only [loadP2]
        split_ifs
        · rw [hSn]; exact (getD_query_valid 0 fun _ hq =>
            phase2LcpQueries_valid (superblockStart_add_le h4) hq).2
        · omega)
  have hst4_eq : ∀ k : Fin M, ∃ a2 : ℕ,
      st4 k =
        { st3 k with
          curQuery := loadP2 k (st3 k),
          matchedBlocks := scanMatchingBlocks (2 * S.length) M
            (loadP2 k (st3 k)).1 (loadP2 k (st3 k)).2
            (modDecompTable p (x : ZMod p) (doubled S) M ℓ' ⟨(loadP2 k (st3 k)).1 % M,
              Nat.mod_lt _ hM⟩)
            (modDecompTable p (x : ZMod p) (doubled S) M ℓ' ⟨(loadP2 k (st3 k)).2 % M,
              Nat.mod_lt _ hM⟩)
            (2 * ℓ') 0,
          fetchedTabI := [], fetchedTabJ := [], fetchedWinI := [],
          repFp := emptyFp, repRaw := emptyRaw, ans2 := [a2] } ∧
      (IsFixedLenCollisionFree p (x : ZMod p) (doubled S) M →
        a2 = lcpAt (doubled S) (loadP2 k (st3 k)).1 (loadP2 k (st3 k)).2) := hSlot3.1
  -- Structural summary of `st4 k` for all `k : Fin M`.
  have hst4_shape : ∀ k : Fin M,
      (st4 k).superblock = S.extract (superblockStart n ℓ' k.val)
        (superblockStart n ℓ' k.val + 4 * ℓ') ∧
      palMPCStateWords (st4 k) ≤ 10 * ℓ' + 20 ∧
      (IsFixedLenCollisionFree p (x : ZMod p) (doubled S) M →
        1 ≤ k.val → k.val ≤ q - 3 →
        let F := (S.extract (superblockStart n ℓ' k.val)
          (superblockStart n ℓ' k.val + 4 * ℓ')).toArray
        let i_k := superblockStart n ℓ' k.val
        let q1 := phase1LcpQueries F n i_k ℓ'
        let a0 := lcpAt (doubled S) (q1.getD 0 (0, 0)).1 (q1.getD 0 (0, 0)).2
        let a1 := lcpAt (doubled S) (q1.getD 1 (0, 0)).1 (q1.getD 1 (0, 0)).2
        let q2 := phase2LcpQueries F n i_k ℓ' [a0, a1]
        let a2 := lcpAt (doubled S) (q2.getD 0 (0, 0)).1 (q2.getD 0 (0, 0)).2
        (st4 k).ans1 = [a0, a1] ∧ (st4 k).ans2 = [a2]) := by
    intro k
    obtain ⟨a2, ha2_eq, ha2_cf⟩ := hst4_eq k
    obtain ⟨a1, ha1_eq, ha1_cf⟩ := hst3_eq k
    obtain ⟨a0, ha0_eq, ha0_cf⟩ := hst2_eq k
    refine ⟨?_, ?_, ?_⟩
    · simp [ha2_eq, ha1_eq, ha0_eq, hst1_eq k, hst0_eq k]
    · rw [ha2_eq, ha1_eq, ha0_eq, hst1_eq k, hst0_eq k, palMPCStateWords_eq, palMPCBaseWords_eq]
      have h1 := length_extract_add (S := S) (i := superblockStart n ℓ' k.val) (m := 4 * ℓ')
        (by rw [hSn]; exact superblockStart_add_le h4)
      have h2 := length_rawWindow_le (doubled S) ℓ' k.val
      simp only [h1, length_modDecompTable, List.length_nil, List.length_cons, List.length_append,
        emptyFp, emptyRaw, repStateWords_mk_init]
      omega
    · intro hcf hk1 hk2
      have h0' : a0 = lcpAt (doubled S) (loadP1 0 k (st1 k)).1 (loadP1 0 k (st1 k)).2 :=
        ha0_cf hcf
      have h1' : a1 = lcpAt (doubled S) (loadP1 1 k (st2 k)).1 (loadP1 1 k (st2 k)).2 :=
        ha1_cf hcf
      have h2' : a2 = lcpAt (doubled S) (loadP2 k (st3 k)).1 (loadP2 k (st3 k)).2 := ha2_cf hcf
      have hsb1 : (st1 k).superblock =
          S.extract (superblockStart n ℓ' k.val) (superblockStart n ℓ' k.val + 4 * ℓ') := by
        simp [hst1_eq k, hst0_eq k]
      have hsb2 : (st2 k).superblock =
          S.extract (superblockStart n ℓ' k.val) (superblockStart n ℓ' k.val + 4 * ℓ') := by
        simp [ha0_eq, hst1_eq k, hst0_eq k]
      have hsb3 : (st3 k).superblock =
          S.extract (superblockStart n ℓ' k.val) (superblockStart n ℓ' k.val + 4 * ℓ') := by
        simp [ha1_eq, ha0_eq, hst1_eq k, hst0_eq k]
      have hans1_3 : (st3 k).ans1 = [a0, a1] := by
        simp [ha1_eq, ha0_eq]
      have hcond : 1 ≤ k.val ∧ k.val ≤ q - 3 := ⟨hk1, hk2⟩
      have ha0_val : a0 = lcpAt (doubled S)
          ((phase1LcpQueries (S.extract (superblockStart n ℓ' k.val)
            (superblockStart n ℓ' k.val + 4 * ℓ')).toArray n
            (superblockStart n ℓ' k.val) ℓ').getD 0 (0, 0)).1
          ((phase1LcpQueries (S.extract (superblockStart n ℓ' k.val)
            (superblockStart n ℓ' k.val + 4 * ℓ')).toArray n
            (superblockStart n ℓ' k.val) ℓ').getD 0 (0, 0)).2 := by
        rw [h0']; simp [loadP1, hcond, hsb1]
      have ha1_val : a1 = lcpAt (doubled S)
          ((phase1LcpQueries (S.extract (superblockStart n ℓ' k.val)
            (superblockStart n ℓ' k.val + 4 * ℓ')).toArray n
            (superblockStart n ℓ' k.val) ℓ').getD 1 (0, 0)).1
          ((phase1LcpQueries (S.extract (superblockStart n ℓ' k.val)
            (superblockStart n ℓ' k.val + 4 * ℓ')).toArray n
            (superblockStart n ℓ' k.val) ℓ').getD 1 (0, 0)).2 := by
        rw [h1']; simp [loadP1, hcond, hsb2]
      have ha2_val : a2 = lcpAt (doubled S)
          ((phase2LcpQueries (S.extract (superblockStart n ℓ' k.val)
            (superblockStart n ℓ' k.val + 4 * ℓ')).toArray n (superblockStart n ℓ' k.val) ℓ'
            [a0, a1]).getD 0 (0, 0)).1
          ((phase2LcpQueries (S.extract (superblockStart n ℓ' k.val)
            (superblockStart n ℓ' k.val + 4 * ℓ')).toArray n (superblockStart n ℓ' k.val) ℓ'
            [a0, a1]).getD 0 (0, 0)).2 := by
        rw [h2']; simp [loadP2, hcond, hsb3, hans1_3]
      refine ⟨?_, ?_⟩
      · simp [ha2_eq, ha1_eq, ha0_eq, ha0_val, ha1_val]
      · simp only [ha2_eq, ha2_val, ha0_val, ha1_val]
  -- Final round `mpcFinalRound` local memory and work bounds.
  have hfin_no_msg : ∀ k : Fin M,
      rFin.sentWords palMPCMsgWords st4 k = 0 ∧ rFin.recvWords palMPCMsgWords st4 k = 0 := by
    intro k
    have hout : ∀ z : Fin M, rFin.outgoing st4 z = [] := fun z => by
      rw [MPCRound.outgoing_eq]
      unfold rFin mpcFinalRound
      simp only [hsmall, ↓reduceIte]
      split_ifs <;> rfl
    refine ⟨by rw [MPCRound.sentWords_eq_sum, hout k]; rfl, ?_⟩
    rw [MPCRound.recvWords_eq_sum, MPCRound.inbox_eq_nil_of_outgoing_nil hout]
    rfl
  have hfin_st_w : ∀ k : Fin M, palMPCStateWords (rFin.step st4 k) ≤ 50 * ℓ' + 36 := by
    intro k
    have hw4 := (hst4_shape k).2.1
    have hclr : (st4 k).outRadii = [] := by
      obtain ⟨a2, ha2, _⟩ := hst4_eq k; obtain ⟨a1, ha1, _⟩ := hst3_eq k
      obtain ⟨a0, ha0, _⟩ := hst2_eq k; simp [ha2, ha1, ha0, hst1_eq k, hst0_eq k]
    rw [MPCRound.step_apply]
    unfold rFin mpcFinalRound
    simp only [hsmall, ↓reduceIte]
    split_ifs
    · rw [palMPCStateWords_eq, palMPCBaseWords_eq] at hw4 ⊢
      simp only [List.length_map, List.length_range, hclr, List.length_nil] at hw4 ⊢
      omega
    · rw [palMPCStateWords_eq, palMPCBaseWords_eq] at hw4 ⊢
      simp only [List.length_map, List.length_range, hclr, List.length_nil] at hw4 ⊢
      omega
    · rw [palMPCStateWords_eq, palMPCBaseWords_eq] at hw4 ⊢
      simp only [List.length_map, List.length_range, hclr, List.length_nil] at hw4 ⊢
      omega
    · exact hw4.trans (by omega)
  have hfin_loc : maxLocalMemRounds palMPCStateWords palMPCMsgWords [rFin] st4 ≤
      50 * ℓ' + 36 := by
    refine maxLocalMemRounds_cons_le _ _ _ _ _ (fun k => ?_)
      (maxLocalMemRounds_nil_le _ _ _ fun k => hfin_st_w k)
    have h1 := (hst4_shape k).2.1
    have h2 := hfin_st_w k
    have hmid : (rFin.localStep k (st4 k)).1 = rFin.step st4 k := rfl
    exact MPCRound.localMem_le (by omega) (by rw [hmid]; omega) h2
      (by rw [(hfin_no_msg k).1]; exact Nat.zero_le _)
      (by rw [(hfin_no_msg k).2]; exact Nat.zero_le _)
  have hfin_wrk : totalWorkRounds palMPCMsgWords [rFin] st4 ≤ M * (18 * ℓ' + 20) := by
    simp only [totalWorkRounds_cons, totalWorkRounds_nil, add_zero]
    calc
      ∑ k : Fin M, rFin.localWork palMPCMsgWords st4 k ≤ ∑ _k : Fin M, (18 * ℓ' + 20) :=
        Finset.sum_le_sum fun k _ => by
          rw [MPCRound.localWork_eq, (hfin_no_msg k).1, (hfin_no_msg k).2]
          have hFlen : (st4 k).superblock.toArray.size = 4 * ℓ' := by
            rw [(hst4_shape k).1]
            simp only [List.size_toArray]
            exact length_extract_add (by rw [hSn]; exact superblockStart_add_le h4)
          have hms := manacherSteps_le (st4 k).superblock.toArray
          have hbw := (lemma_LCPs_time_space (st4 k).superblock.toArray ℓ' hFlen).1
          unfold rFin mpcFinalRound
          simp only [hsmall, ↓reduceIte]
          split_ifs <;> dsimp only <;> omega
      _ = M * (18 * ℓ' + 20) := by simp
  -- Combine `maxLocalMem`, `maxTotalMem`, and `totalTime`.
  have hsw_eq : P.stateWords = palMPCStateWords := rfl
  have hmw_eq : P.msgWords = palMPCMsgWords := rfl
  have hloc : P.maxLocalMem S ≤ 50 * ℓ' + 36 := by
    rw [MPCProtocol.maxLocalMem_eq, hinit_eq, hrounds_eq, hsw_eq, hmw_eq]
    have h1_loc : maxLocalMemRounds palMPCStateWords palMPCMsgWords [rMod] st0 ≤ 50 * ℓ' + 36 := by
      refine maxLocalMemRounds_cons_le _ _ _ _ _ (fun k => (hR1.2.1 k).trans (by omega))
        (maxLocalMemRounds_nil_le _ _ _ fun k => ?_)
      have h1w : palMPCStateWords (rMod.step st0 k) ≤ 12 * ℓ' + 16 := by
        have hloc1 := hR1.2.1 k
        rw [MPCRound.localMem_eq] at hloc1
        dsimp only [rMod] at hloc1 ⊢
        omega
      exact h1w.trans (by omega)
    have hSlot1_loc : maxLocalMemRounds palMPCStateWords palMPCMsgWords rsSlot1 st1 ≤
        50 * ℓ' + 36 := hSlot1.2.1
    have hSlot2_loc : maxLocalMemRounds palMPCStateWords palMPCMsgWords rsSlot2 st2 ≤
        50 * ℓ' + 36 := hSlot2.2.1
    have hSlot3_loc : maxLocalMemRounds palMPCStateWords palMPCMsgWords rsSlot3 st3 ≤
        50 * ℓ' + 36 := hSlot3.2.1
    apply maxLocalMemRounds_append_le
    · apply maxLocalMemRounds_append_le
      · apply maxLocalMemRounds_append_le
        · apply maxLocalMemRounds_append_le
          · exact h1_loc
          · exact hSlot1_loc
        · simpa only [runMPCRounds_append] using hSlot2_loc
      · simpa only [runMPCRounds_append] using hSlot3_loc
    · simpa only [runMPCRounds_append] using hfin_loc
  have htotM : P.maxTotalMem S ≤ M * (50 * ℓ' + 36) :=
    maxTotalMemRounds_le_mul_maxLocalMemRounds _ _ _ _ hloc
  have htotT : P.totalTime S ≤ M * (1160 * ℓ' + 500) := by
    rw [MPCProtocol.totalTime_eq, hinit_eq, hrounds_eq, hsw_eq, hmw_eq]
    simp only [totalWorkRounds_append, runMPCRounds_append]
    have hinit_sum : ∑ k : Fin M, palMPCStateWords (st0 k) ≤ M * (10 * ℓ' + 16) := by
      calc
        ∑ k : Fin M, palMPCStateWords (st0 k) ≤ ∑ _k : Fin M, (10 * ℓ' + 16) :=
          Finset.sum_le_sum fun k _ => hst0_w k
        _ = M * (10 * ℓ' + 16) := by simp
    have hr1_sum : totalWorkRounds palMPCMsgWords [rMod] st0 ≤ M * (36 * ℓ' + 12) := by
      simp only [totalWorkRounds_cons, totalWorkRounds_nil, add_zero]
      calc
        ∑ k : Fin M, rMod.localWork palMPCMsgWords st0 k ≤ ∑ _k : Fin M, (36 * ℓ' + 12) :=
          Finset.sum_le_sum fun k _ => hR1.2.2 k
        _ = M * (36 * ℓ' + 12) := by simp
    have hw1 : totalWorkRounds palMPCMsgWords rsSlot1 st1 ≤ M * (360 * ℓ' + 150) := hSlot1.2.2
    have hw2 : totalWorkRounds palMPCMsgWords rsSlot2 st2 ≤ M * (360 * ℓ' + 150) := hSlot2.2.2
    have hw3 : totalWorkRounds palMPCMsgWords rsSlot3 st3 ≤ M * (360 * ℓ' + 150) := hSlot3.2.2
    have hsum_coef :
        M * (10 * ℓ' + 16) +
        (M * (36 * ℓ' + 12) + M * (360 * ℓ' + 150) + M * (360 * ℓ' + 150) +
          M * (360 * ℓ' + 150) + M * (18 * ℓ' + 20)) ≤ M * (1160 * ℓ' + 500) := by
      have : M * (10 * ℓ' + 16) +
          (M * (36 * ℓ' + 12) + M * (360 * ℓ' + 150) + M * (360 * ℓ' + 150) +
            M * (360 * ℓ' + 150) + M * (18 * ℓ' + 20)) = M * (1144 * ℓ' + 498) := by ring
      rw [this]
      exact Nat.mul_le_mul_left M (by omega)
    dsimp only [st1, st2, st3, st4] at hw1 hw2 hw3 hfin_wrk
    omega
  -- Exactness under `IsFixedLenCollisionFree`.
  refine ⟨hrounds, hloc, htotM, htotT, fun hcf => ?_⟩
  funext c
  have hrun_all : runMPCRounds P.rounds (P.init S) = rFin.step st4 := by
    rw [hinit_eq, hrounds_eq]
    simp only [runMPCRounds_append]
    rfl
  rw [MPCProtocol.eval_eq, hrun_all]
  unfold P mpcPalindromesForKey collectRadiiMPC
  simp only [hsmall, ↓reduceIte]
  have hq4 : 4 ≤ q := by
    dsimp only [q]; rw [Nat.le_div_iff_mul_le (by omega)]; omega
  by_cases hc : c ≤ 2 * n
  · have hcov := superblock_covers_all_centers h4 hℓ hMℓ_cov hc
    set own_nat := centerOwner n ℓ' c
    have hown_lt : own_nat < M := hcov.1
    have hmin_eq : min (M - 1) own_nat = own_nat := by omega
    set own : Fin M := ⟨own_nat, hown_lt⟩
    have hfin_eq : (⟨min (M - 1) own_nat, by omega⟩ : Fin M) = own := Fin.ext hmin_eq
    rw [hfin_eq]
    rcases hcov.2 with ⟨h0, hc0⟩ | ⟨hq2, hcr⟩ | ⟨hk1, hk2, hcB2⟩
    · -- Left boundary machine `0`.
      have hown0 : own.val = 0 := h0
      have hsb0 : (st4 own).superblock = S.extract 0 (4 * ℓ') := by
        rw [(hst4_shape own).1, hown0, superblockStart_zero, zero_add]
      rw [MPCRound.step_apply]
      unfold rFin mpcFinalRound
      simp only [hsmall, ↓reduceIte, hown0, hsb0]
      rw [find?_map_pair_mpc (List.mem_range.mpr (by omega)), getD_manacher]
      exact radius_prefix_boundary (by rw [hSn]; omega) hc0
    · -- Right boundary machine `q - 2`.
      have hown_e : own.val = n / ℓ' - 2 := hq2
      have hq_ne0 : n / ℓ' - 2 ≠ 0 := by omega
      have hsbR : (st4 own).superblock = S.extract (n - 4 * ℓ') n := by
        rw [(hst4_shape own).1, hown_e,
          superblockStart_of_not_add_four_le hq_ne0 (by omega),
          show n - 4 * ℓ' + 4 * ℓ' = n by omega]
      rw [MPCRound.step_apply]
      unfold rFin mpcFinalRound
      simp only [hsmall, ↓reduceIte, hown_e, hq_ne0, hsbR]
      set F := (S.extract (n - 4 * ℓ') n).toArray
      have hmem_c : c ∈ (List.range (4 * ℓ' + 1)).map fun t => 2 * n - 4 * ℓ' + t := by
        rw [List.mem_map]
        exact ⟨c - (2 * n - 4 * ℓ'), List.mem_range.mpr (by omega), by omega⟩
      have hmap_eq : ((List.range (4 * ℓ' + 1)).map fun t =>
          (2 * n - 4 * ℓ' + t, (manacher F).getD (2 * n - 4 * ℓ' + t - 2 * (n - 4 * ℓ')) 0)) =
        (((List.range (4 * ℓ' + 1)).map fun t => 2 * n - 4 * ℓ' + t).map fun u =>
          (u, (manacher F).getD (u - 2 * (n - 4 * ℓ')) 0)) := by
        rw [List.map_map]; rfl
      rw [hmap_eq, find?_map_pair_mpc hmem_c, getD_manacher]
      simpa only [hSn] using radius_suffix_boundary (S := S) (by omega) (by omega) (by omega)
    · -- Interior block machine `1 ≤ k ≤ q - 3` (Lemma 3.2!).
      have hne0 : own.val ≠ 0 := by dsimp [own]; omega
      have hneq2 : own.val ≠ n / ℓ' - 2 := by dsimp [own]; omega
      have hle3 : own.val ≤ n / ℓ' - 3 := hk2
      have hsbI := (hst4_shape own).1
      have hans := (hst4_shape own).2.2 hcf hk1 hk2
      rw [MPCRound.step_apply]
      unfold rFin mpcFinalRound
      simp only [hsmall, ↓reduceIte, hne0, hneq2, hle3]
      set i_k := superblockStart n ℓ' own.val
      have hmem_c : c ∈ (List.range (2 * ℓ')).map fun t => 2 * i_k + 2 * ℓ' + 1 + t := by
        rw [List.mem_map]
        exact ⟨c - (2 * i_k + 2 * ℓ' + 1),
          List.mem_range.mpr (by have := hcB2.1; have := hcB2.2; omega),
          by have := hcB2.1; omega⟩
      rw [find?_map_pair_mpc hmem_c]
      dsimp only
      rw [hsbI, hans.1, hans.2]
      rw [blockRadiusFromAnswers_slots_eq (lcpAt (doubled S)) hcB2]
      rw [← hSn]
      exact lemma_LCPs_correct (S := S) (F := (S.extract i_k (i_k + 4 * ℓ')).toArray)
        rfl (by rw [hSn]; exact superblockStart_add_le h4) hcB2
  · -- Out-of-range center `2 * n < c`: `radius S c = 0`, and no machine emits `c`.
    have hnone : ((rFin.step st4 ⟨min (M - 1) (centerOwner n ℓ' c), by omega⟩).outRadii.find?
        fun u => u.1 == c) = none := by
      rw [List.find?_eq_none]
      intro u hu
      simp only [beq_iff_eq]
      set own : Fin M := ⟨min (M - 1) (centerOwner n ℓ' c), by omega⟩
      rw [MPCRound.step_apply] at hu
      unfold rFin mpcFinalRound at hu
      simp only [hsmall, ↓reduceIte] at hu
      split_ifs at hu
      · rw [List.mem_map] at hu; obtain ⟨t, ht, rfl⟩ := hu
        rw [List.mem_range] at ht; omega
      · rw [List.mem_map] at hu; obtain ⟨t, ht, rfl⟩ := hu
        rw [List.mem_range] at ht; omega
      · rw [List.mem_map] at hu; obtain ⟨v, hv, rfl⟩ := hu
        rw [List.mem_map] at hv; obtain ⟨t, ht, rfl⟩ := hv
        rw [List.mem_range] at ht
        have hsb := superblockStart_add_le (k := own.val) h4
        dsimp only [own] at hsb ⊢
        omega
      · have hclr : (st4 own).outRadii = [] := by
          obtain ⟨a2, ha2, _⟩ := hst4_eq own; obtain ⟨a1, ha1, _⟩ := hst3_eq own
          obtain ⟨a0, ha0, _⟩ := hst2_eq own; simp [ha2, ha1, ha0, hst1_eq own, hst0_eq own]
        rw [hclr] at hu; simp at hu
    rw [hnone, radius_eq_zero_of_length_lt (by omega)]

/-- **Deterministic exactness and resource bounds of `mpcPalindromesForKey`**:
round count (`≤ 53`), local memory (`≤ 50ℓ' + 36`), total memory (`≤ M · (50ℓ' + 36)`), and total
time (`≤ M · (1160ℓ' + 500)`) hold unconditionally for every key `x : (ZMod p)ˣ`, and when `x` is
length-`M`-collision-free on `S' = S · S^R`, the output equals `radius S` everywhere. -/
theorem mpcPalindromesForKey_spec {M n ℓ' p : ℕ} (hM : 0 < M) (hMℓ : M ≤ ℓ')
    (x : (ZMod p)ˣ) {S : List ℕ} (hSn : S.length = n) (_hn : 1 ≤ n) (hℓ : 1 ≤ ℓ')
    (hMℓ_cov : n ≤ M * ℓ') :
    let P := mpcPalindromesForKey M n ℓ' p hM x
    P.numRounds ≤ 53 ∧
    P.maxLocalMem S ≤ 50 * ℓ' + 36 ∧
    P.maxTotalMem S ≤ M * (50 * ℓ' + 36) ∧
    P.totalTime S ≤ M * (1160 * ℓ' + 500) ∧
    (IsFixedLenCollisionFree p (x : ZMod p) (doubled S) M → P.eval S = radius S) := by
  by_cases hsmall : n ≤ 4 * ℓ'
  · exact mpcPalindromesForKey_spec_small hM x hSn hsmall
  · exact mpcPalindromesForKey_spec_large hM hMℓ x hSn hℓ hMℓ_cov hsmall

/-- **Theorem 3.6 (`the:main`)**: For any constant `ε ∈ (0, 1/2]` and any w.h.p. exponent `c ≥ 0`,
there exist explicit universal constants `R = 53, C_loc, C_mem, C_time` such that for every
alphabet size `σ` and every string `S` of length `n ≥ 1` over `[0, σ)`, there is a concrete
`RandomizedMPCProtocol` computing all `2n + 1` maximal palindrome radii `radius S` in:
- at most `R = 53` MPC rounds (`O(1)`),
- at most `C_loc · n^{1 - ε}` local memory per machine,
- at most `C_mem · n` total memory across all machines, and
- at most `C_time · n` total running time across all machines,
succeeding with probability at least `1 - n^{-c}` (and deterministically exact on every
length-`M`-collision-free Karp–Rabin key). -/
theorem theorem_main_mpc {ε c : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) (hc0 : 0 ≤ c) :
    ∃ (R : ℕ) (C_loc C_mem C_time : ℝ),
      0 < C_loc ∧ 0 < C_mem ∧ 0 < C_time ∧
      ∀ {σ : ℕ} (S : List ℕ),
        1 ≤ S.length → (∀ a ∈ S, a < σ) →
        ∃ (M p : ℕ) (_ : Fact p.Prime)
          (P : RandomizedMPCProtocol M (ZMod p)ˣ (List ℕ) (ℕ → ℕ)
            (PalMPCState M p) (PalMPCMsg M p)),
          (∀ x, (P.protocol x).numRounds ≤ R) ∧
          (∀ x, ((P.protocol x).maxLocalMem S : ℝ) ≤ C_loc * (S.length : ℝ) ^ (1 - ε)) ∧
          (∀ x, ((P.protocol x).maxTotalMem S : ℝ) ≤ C_mem * (S.length : ℝ)) ∧
          (∀ x, ((P.protocol x).totalTime S : ℝ) ≤ C_time * (S.length : ℝ)) ∧
          1 - (S.length : ℝ) ^ (-c) ≤ P.successProb S (radius S) := by
  refine ⟨53, 200, 200, 3500, by norm_num, by norm_num, by norm_num, ?_⟩
  intro σ S hn hS
  set n := S.length with hn_def
  set M := mpcMachines n ε
  set ℓ' := mpcBlockLen n ε
  have hε1 : ε < 1 := by linarith
  have hg := ampc_geometry hn hε0 hε1
  have hMℓ : M ≤ ℓ' := mpc_geometry hn hε0 hε_half
  have hM1 : 1 ≤ M := hg.1
  have hℓ1 : 1 ≤ ℓ' := hg.2.1
  have hMn : M ≤ n := hg.2.2.1
  have hn_Mℓ : n ≤ M * ℓ' := hg.2.2.2.2.2.1
  have hMℓ_2n : M * ℓ' ≤ 2 * n := hg.2.2.2.2.2.2.1
  have hℓ_rpow : (ℓ' : ℝ) ≤ 3 * (n : ℝ) ^ (1 - ε) := hg.2.2.2.2.2.2.2
  -- Pick prime `p ≥ max(σ, (2n)^{3+c})` via Bertrand's postulate.
  set thr : ℕ := max σ (Nat.ceil (((2 * n : ℕ) : ℝ) ^ (3 + c)))
  obtain ⟨p, hp_prime, hp_ge, _⟩ := exists_prime_ge_le_two_mul thr
  have : Fact p.Prime := ⟨hp_prime⟩
  refine ⟨M, p, ⟨hp_prime⟩, mpcMaximalPalindromes M n ℓ' p (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (mpcPalindromesForKey_spec (by omega) hMℓ x hn_def.symm hn hℓ1 hn_Mℓ).1
  · intro x
    have hloc := (mpcPalindromesForKey_spec (by omega) hMℓ x hn_def.symm hn hℓ1 hn_Mℓ).2.1
    have hloc_r : ((mpcPalindromesForKey M n ℓ' p (by omega) x).maxLocalMem S : ℝ) ≤
        50 * (ℓ' : ℝ) + 36 := by exact_mod_cast hloc
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - ε) := Real.one_le_rpow hn_r (by linarith)
    change ((mpcPalindromesForKey M n ℓ' p (by omega) x).maxLocalMem S : ℝ) ≤
      200 * (n : ℝ) ^ (1 - ε)
    nlinarith
  · intro x
    have htot := (mpcPalindromesForKey_spec (by omega) hMℓ x hn_def.symm hn hℓ1 hn_Mℓ).2.2.1
    have htot_nat : (mpcPalindromesForKey M n ℓ' p (by omega) x).maxTotalMem S ≤ 136 * n := by
      have : M * (50 * ℓ' + 36) = 50 * (M * ℓ') + 36 * M := by ring
      omega
    have htot_r : ((mpcPalindromesForKey M n ℓ' p (by omega) x).maxTotalMem S : ℝ) ≤
        136 * (n : ℝ) := by exact_mod_cast htot_nat
    change ((mpcPalindromesForKey M n ℓ' p (by omega) x).maxTotalMem S : ℝ) ≤ 200 * (n : ℝ)
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  · intro x
    have htime := (mpcPalindromesForKey_spec (by omega) hMℓ x hn_def.symm hn hℓ1 hn_Mℓ).2.2.2.1
    have htime_nat : (mpcPalindromesForKey M n ℓ' p (by omega) x).totalTime S ≤ 2820 * n := by
      have : M * (1160 * ℓ' + 500) = 1160 * (M * ℓ') + 500 * M := by ring
      omega
    have htime_r : ((mpcPalindromesForKey M n ℓ' p (by omega) x).totalTime S : ℝ) ≤
        2820 * (n : ℝ) := by exact_mod_cast htime_nat
    change ((mpcPalindromesForKey M n ℓ' p (by omega) x).totalTime S : ℝ) ≤ 3500 * (n : ℝ)
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  · -- High-probability correctness `≥ 1 - n^{-c}` via `fact_KR_fixedLen` with `L = M`.
    rw [RandomizedMPCProtocol.successProb_eq]
    unfold mpcMaximalPalindromes
    dsimp only
    have hsub : {x : (ZMod p)ˣ | IsFixedLenCollisionFree p (x : ZMod p) (doubled S) M} ⊆
        {x : (ZMod p)ˣ | (mpcPalindromesForKey M n ℓ' p (by omega) x).eval S = radius S} := by
      intro x hx
      exact (mpcPalindromesForKey_spec (by omega) hMℓ x hn_def.symm hn hℓ1 hn_Mℓ).2.2.2.2 hx
    have hmono :
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod p)ˣ).toOuterMeasure
          {x : (ZMod p)ˣ | IsFixedLenCollisionFree p (x : ZMod p) (doubled S) M}).toReal ≤
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod p)ˣ).toOuterMeasure
          {x : (ZMod p)ˣ |
            (mpcPalindromesForKey M n ℓ' p (by omega) x).eval S = radius S}).toReal := by
      have hne_top :
          (Cslib.Probability.PMF.uniformOfFintype (ZMod p)ˣ).toOuterMeasure
            {x : (ZMod p)ˣ |
              (mpcPalindromesForKey M n ℓ' p (by omega) x).eval S = radius S} ≠ ⊤ := by
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        calc
          _ ≤ (Cslib.Probability.PMF.uniformOfFintype (ZMod p)ˣ).toOuterMeasure Set.univ :=
            MeasureTheory.measure_mono (Set.subset_univ _)
          _ = 1 := by rw [PMF.toOuterMeasure_apply_eq_one_iff]; exact Set.subset_univ _
      exact ENNReal.toReal_mono hne_top (MeasureTheory.measure_mono hsub)
    have hS_d : ∀ a ∈ doubled S, a < σ := fun a ha => hS a (mem_doubled.mp ha)
    have hσp : σ ≤ p := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hp_ge)
    have hpr : ((doubled S).length : ℝ) ^ (3 + c) ≤ (p : ℝ) := by
      rw [length_doubled]
      have h1 : ((2 * n : ℕ) : ℝ) ^ (3 + c) ≤ (Nat.ceil (((2 * n : ℕ) : ℝ) ^ (3 + c)) : ℝ) :=
        Nat.le_ceil _
      have h2 : Nat.ceil (((2 * n : ℕ) : ℝ) ^ (3 + c)) ≤ p :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hp_ge)
      have h2r : (Nat.ceil (((2 * n : ℕ) : ℝ) ^ (3 + c)) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h1.trans h2r
    have hkr := fact_KR_fixedLen (p := p) (σ := σ) (L := M) (S := doubled S) (c := c)
      (by rw [length_doubled]; omega) hM1 (by rw [length_doubled]; omega) hS_d hσp hpr
    have h2n_pow : ((doubled S).length : ℝ) ^ (-c) ≤ (n : ℝ) ^ (-c) := by
      rw [length_doubled]
      have hle : (n : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * n)
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < n)) hle (by linarith)
    linarith

/-! ### Part 3: Longest Palindromic Substring (LPS) Extraction from Maximal Palindromes -/

/-- The length of the longest palindromic substring of `S`
(`Cslib.Algorithms.Lean.Palindrome.longestPalindrome`) equals the maximum of
`2 * radius S c + c % 2` over all `2|S| + 1` centers `c ≤ 2|S|`. Thus computing all maximal
palindromes via `theorem_main_mpc` or `corollary_main_ampc` immediately yields the Longest
Palindromic Substring (LPS). -/
theorem longestPalindrome_length_eq_max_radii {α : Type*} [DecidableEq α] (S : List α) :
    (longestPalindrome S).length =
      (List.range (2 * S.length + 1)).foldl
        (fun acc c => max acc (2 * radius S c + c % 2)) 0 := by
  have hge_of_mem : ∀ (l : List ℕ) (init c : ℕ), c ∈ l →
      2 * radius S c + c % 2 ≤ l.foldl (fun acc x => max acc (2 * radius S x + x % 2)) init := by
    intro l
    induction l with
    | nil => intro _ _ hc; simp at hc
    | cons a tl ih =>
      intro init c hc
      have hmono : ∀ (l' : List ℕ) (u : ℕ),
          u ≤ l'.foldl (fun acc x => max acc (2 * radius S x + x % 2)) u := by
        intro l'
        induction l' with
        | nil => intro _; exact le_rfl
        | cons b _ ih' => intro u; exact le_trans (le_max_left _ _) (ih' _)
      rcases List.mem_cons.mp hc with rfl | htl
      · exact le_trans (le_max_right _ _) (hmono tl _)
      · exact ih _ c htl
  have hle_of_all : ∀ (l : List ℕ) (init B : ℕ),
      init ≤ B → (∀ c ∈ l, 2 * radius S c + c % 2 ≤ B) →
      l.foldl (fun acc x => max acc (2 * radius S x + x % 2)) init ≤ B := by
    intro l
    induction l with
    | nil => intro _ _ h _; exact h
    | cons a tl ih =>
      intro init B hinit hall
      exact ih _ B (max_le hinit (hall a List.mem_cons_self))
        (fun c hc => hall c (List.mem_cons_of_mem a hc))
  apply le_antisymm
  · obtain ⟨c, hc, hlen⟩ := exists_length_le_radius_of_isInfix
      (longestPalindrome_isInfix S) (palindrome_longestPalindrome S)
    exact hlen.trans (hge_of_mem _ 0 c (List.mem_range.mpr (by omega)))
  · refine hle_of_all _ 0 _ (Nat.zero_le _) fun c hc => ?_
    rw [List.mem_range] at hc
    rw [← length_maxPalindrome S (by omega)]
    exact length_le_longestPalindrome (maxPalindrome_isInfix S c) (palindrome_maxPalindrome S c)

end Papers.arxiv_2511_13014
