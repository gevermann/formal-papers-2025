module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, George B. Mertzios, Paul G.
   Spirakis, "Maintaining Bipartite Colourings on Temporal Graphs on a Budget",
   arXiv:2511.20338, https://arxiv.org/abs/2511.20338. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20338.FPTWordRAMSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Phase 1 DP-Table Correctness and Amortized Cost on the Word-RAM

Certifies the snapshot loop `iterate phase1Step` of **Algorithm 1** (`alg:bipartite_colour`,
`main.tex:489–511`), establishing that after `T` iterations every snapshot `i < T` has:
1. All `2 ^ |Components(𝒢.snapshot i)|` proper `2`-colourings stored bijectively at
   `tmpAllColsBase + i * (2 ^ k * n)` (`ColoringsAt`).
2. Exact DP table values `dpTable 𝒢 hBip i _ ψ` stored at `tmpDpBBase + i * 2 ^ k + m`.
3. Attaining predecessor indices stored at `tmpDpPredBase + i * 2 ^ k + m` for `0 < i`.
4. Total Phase 1 memory-query cost bounded by
   `T * (11 * n + 1 + (6 * n + 2) * 2 ^ k + (2 * n + 3) * 2 ^ (2 * k)) + 5 * totalArcs 𝒢`.

## Main definitions

* `Papers.arxiv_2511_20338.Phase1Result`

## Main results

* `Papers.arxiv_2511_20338.phase1_spec_and_cost`
-/

public section

namespace Papers.arxiv_2511_20338

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.OddCycleTransversal
  (fillRange fillRange_spec memoryCost_fillRange_le)

attribute [local client_simps] StateTransitionSpec.clientState runClient_read runClient_write
  runClient_allocDirty runClient_ite StateTransitionSpec.clientState_map
  memoryCost_bind' memoryCost_pure memoryCost_ite

/-- Postcondition of Phase 1 (`iterate phase1Step`) on `𝒢 : TemporalGraph (Fin n) T` with
component bound `k`: stores exact colouring tables, DP table `B[·, i]`, and predecessor pointers
`pred[·, i]` for all snapshots `i < T`. -/
@[expose] def Phase1Result {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj]
    [∀ t, Fintype (𝒢.snapshot t).ConnectedComponent]
    (hBip : 𝒢.IsAlwaysBipartite) (k : ℕ) (s : Memory.State) : Prop :=
  let M := totalArcs 𝒢
  let S := 2 ^ k
  let Sn := S * n
  let allColsBase := tmpAllColsBase n T M
  let dpBBase := tmpDpBBase n T M S
  let dpPredBase := tmpDpPredBase n T M S
  ∀ (i : ℕ) (hi : i < T),
    let ti : Fin T := ⟨i, hi⟩
    let cnt := 2 ^ Fintype.card (𝒢.snapshot ti).ConnectedComponent
    ColoringsAt (𝒢.snapshot ti) cnt (allColsBase + i * Sn) s ∧
    (∀ m < cnt,
      s.mem (dpBBase + i * S + m) =
        dpTable 𝒢 hBip i hi
          (fun v : Fin n => s.mem (allColsBase + i * Sn + m * n + v.1) == 1)) ∧
    (0 < i → ∀ m < cnt,
      let prevTi : Fin T := ⟨i - 1, by omega⟩
      let pm := s.mem (dpPredBase + i * S + m)
      pm < 2 ^ Fintype.card (𝒢.snapshot prevTi).ConnectedComponent ∧
      s.mem (dpBBase + (i - 1) * S + pm) +
        hammingDist
          (fun v : Fin n => s.mem (allColsBase + (i - 1) * Sn + pm * n + v.1) == 1)
          (fun v : Fin n => s.mem (allColsBase + i * Sn + m * n + v.1) == 1) =
        s.mem (dpBBase + i * S + m))

private theorem phase1_dp_col_loop {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj]
    (hBip : 𝒢.IsAlwaysBipartite) {t : ℕ} (ht_pos : 0 < t) (ht_lt : t < T)
    {prevCount curCount costCap prevDpBase prevColsBase curColsBase curDpBase curPredBase : ℕ}
    {t3 : Memory.State}
    (hpc_pos : 0 < prevCount)
    (hdisj_cur : curColsBase + curCount * n ≤ curDpBase)
    (hdisj_pcols : prevColsBase + prevCount * n ≤ curDpBase)
    (hdisj_pdp : prevDpBase + prevCount ≤ curDpBase)
    (hdisj_dp_pr : curDpBase + curCount ≤ curPredBase)
    (hprev_cols : ColoringsAt (𝒢.snapshot ⟨t - 1, by omega⟩) prevCount prevColsBase t3)
    (hprev_dp : ∀ j < prevCount,
      t3.mem (prevDpBase + j) =
        dpTable 𝒢 hBip (t - 1) (by omega)
          (fun v : Fin n => t3.mem (prevColsBase + j * n + v.1) == 1))
    (hprev_cap : ∀ j < prevCount, t3.mem (prevDpBase + j) ≤ costCap)
    (hcur_01 : ∀ m < curCount, ∀ v : Fin n, t3.mem (curColsBase + m * n + v.1) ≤ 1) :
    let dpCtx := (((n, prevCount), costCap),
      ((prevDpBase, prevColsBase), (curDpBase, curPredBase)))
    let t4 := (Memory.spec 0).clientState t3 (iterate dpColStep dpCtx curCount (0, curColsBase))
    (∀ a, (a < curDpBase ∨ curDpBase + curCount ≤ a) →
      (a < curPredBase ∨ curPredBase + curCount ≤ a) → t4.mem a = t3.mem a) ∧
    (∀ m < curCount,
      let pm := t4.mem (curPredBase + m)
      pm < prevCount ∧
      t4.mem (curDpBase + m) =
        dpTable 𝒢 hBip t ht_lt
          (fun v : Fin n => t3.mem (curColsBase + m * n + v.1) == 1) ∧
      t3.mem (prevDpBase + pm) +
        hammingDist
          (fun v : Fin n => t3.mem (prevColsBase + pm * n + v.1) == 1)
          (fun v : Fin n => t3.mem (curColsBase + m * n + v.1) == 1) =
        t4.mem (curDpBase + m)) ∧
    memoryCost (iterate dpColStep dpCtx curCount (0, curColsBase)) t3 ≤
      ((2 * n + 1) * prevCount + 2) * curCount := by
  let dpCtx := (((n, prevCount), costCap),
    ((prevDpBase, prevColsBase), (curDpBase, curPredBase)))
  let ColInv : ℕ → ℕ × ℕ → Memory.State → Prop := fun r st u =>
    st.1 + r = curCount ∧ st.2 = curColsBase + st.1 * n ∧
    (∀ a, (a < curDpBase ∨ curDpBase + st.1 ≤ a) →
      (a < curPredBase ∨ curPredBase + st.1 ≤ a) → u.mem a = t3.mem a) ∧
    ∀ m < st.1,
      let pm := u.mem (curPredBase + m)
      pm < prevCount ∧
      u.mem (curDpBase + m) =
        dpTable 𝒢 hBip t ht_lt
          (fun v : Fin n => t3.mem (curColsBase + m * n + v.1) == 1) ∧
      t3.mem (prevDpBase + pm) +
        hammingDist
          (fun v : Fin n => t3.mem (prevColsBase + pm * n + v.1) == 1)
          (fun v : Fin n => t3.mem (curColsBase + m * n + v.1) == 1) =
        u.mem (curDpBase + m)
  have hcol_loop := iterate_invariant_of dpColStep dpCtx ColInv
    (fun r st u ⟨hr, hrow, hpres_u, hdone_u⟩ => by
      rcases st with ⟨m, curRowBase⟩
      dsimp only at hr hrow hpres_u hdone_u
      have hm_lt : m < curCount := by omega
      have hu_cur : ∀ v : Fin n,
          u.mem (curRowBase + v.1) = t3.mem (curColsBase + m * n + v.1) := by
        intro v
        rw [hrow]
        have h1 : (m + 1) * n ≤ curCount * n := Nat.mul_le_mul_right n (by omega)
        have h2 : (m + 1) * n = m * n + n := by ring
        exact hpres_u _ (Or.inl (by omega)) (Or.inl (by omega))
      have hu_pdp : ∀ j < prevCount, u.mem (prevDpBase + j) = t3.mem (prevDpBase + j) :=
        fun j hj => hpres_u _ (Or.inl (by omega)) (Or.inl (by omega))
      have hu_pcols : ∀ j < prevCount, ∀ v : Fin n,
          u.mem (prevColsBase + j * n + v.1) = t3.mem (prevColsBase + j * n + v.1) := by
        intro j hj v
        have h1 : (j + 1) * n ≤ prevCount * n := Nat.mul_le_mul_right n (by omega)
        have h2 : (j + 1) * n = j * n + n := by ring
        exact hpres_u _ (Or.inl (by omega)) (Or.inl (by omega))
      obtain ⟨hpr_lt, hpr_eq, hpr_min, hdp_st, _⟩ := dpEntryProg_spec_and_cost
        (n := n) (prevCount := prevCount) (costCap := costCap)
        (curRowBase := curRowBase) (prevDpBase := prevDpBase) (prevColsBase := prevColsBase)
        (s := u) hpc_pos
        (fun j hj => by rw [hu_pdp j hj]; exact hprev_cap j hj)
        (fun v => by rw [hu_cur v]; exact hcur_01 m hm_lt v)
        (fun j hj v => by rw [hu_pcols j hj v]; exact hprev_cols.1 j hj v)
      dsimp only at hpr_eq hpr_min
      set resE := (Memory.spec 0).clientResult u
        (dpEntryProg (((n, prevCount), costCap), ((curRowBase, prevDpBase), prevColsBase)))
      have hcur_fn : (fun v : Fin n => u.mem (curRowBase + v.1) == 1) =
          (fun v : Fin n => t3.mem (curColsBase + m * n + v.1) == 1) := by
        funext v; rw [hu_cur v]
      have hprev_fn : ∀ j < prevCount,
          (fun v : Fin n => u.mem (prevColsBase + j * n + v.1) == 1) =
          (fun v : Fin n => t3.mem (prevColsBase + j * n + v.1) == 1) := by
        intro j hj; funext v; rw [hu_pcols j hj v]
      have hresE_dp : resE.1 =
          dpTable 𝒢 hBip t ht_lt
            (fun v : Fin n => t3.mem (curColsBase + m * n + v.1) == 1) := by
        have hdp_eq : dpTable 𝒢 hBip t ht_lt
            (fun v : Fin n => t3.mem (curColsBase + m * n + v.1) == 1) =
            dpTable 𝒢 hBip ((t - 1) + 1) (by omega)
              (fun v : Fin n => t3.mem (curColsBase + m * n + v.1) == 1) := by
          congr 1; omega
        rw [hdp_eq, dpTable_succ]
        refine le_antisymm ?_ ?_
        · refine Finset.le_inf' _ _ fun φ hφ => ?_
          obtain ⟨j, hj_lt, hj_eq⟩ := hprev_cols.2.2.2 φ hφ
          have hle := hpr_min j hj_lt
          rw [hu_pdp j hj_lt, hprev_dp j hj_lt, hcur_fn, hprev_fn j hj_lt, hj_eq] at hle
          exact hle
        · rw [hpr_eq, hu_pdp resE.2 hpr_lt, hprev_dp resE.2 hpr_lt,
            hcur_fn, hprev_fn resE.2 hpr_lt]
          exact Finset.inf'_le
            (f := fun φ => dpTable 𝒢 hBip (t - 1) (by omega) φ +
              hammingDist φ (fun v : Fin n => t3.mem (curColsBase + m * n + v.1) == 1))
            (hprev_cols.2.1 resE.2 hpr_lt)
      obtain ⟨hd_res, hd_mem⟩ := dpColStep_eval n prevCount costCap prevDpBase prevColsBase
        curDpBase curPredBase m curRowBase u hdp_st
      dsimp only [ColInv, dpCtx]
      rw [hd_res, hd_mem]
      refine ⟨by omega, by rw [hrow]; ring, fun a h1 h2 => ?_, fun j hj => ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hpres_u a (by omega) (by omega)
      · by_cases hjm : j < m
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hdone_u j hjm
        · have hjeq : j = m := by omega
          subst j
          rw [Function.update_self, Function.update_of_ne (by omega), Function.update_self]
          refine ⟨hpr_lt, hresE_dp, ?_⟩
          rw [hpr_eq, hu_pdp resE.2 hpr_lt, hcur_fn, hprev_fn resE.2 hpr_lt]
    ) (n := curCount) (a := (0, curColsBase)) (s := t3)
    ⟨Nat.zero_add _, by simp, fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hcol_cost : memoryCost (iterate dpColStep dpCtx curCount (0, curColsBase)) t3 ≤
      ((2 * n + 1) * prevCount + 2) * curCount :=
    memoryCost_iterate_le_of dpColStep ((2 * n + 1) * prevCount + 2) dpCtx
      (fun st u => (dpColStep_basic dpCtx st.1 st.2 u).2.2.2.1) curCount (0, curColsBase) t3
  obtain ⟨hsumC, _, ht4_pres, ht4_done⟩ := hcol_loop
  have hmC : ((Memory.spec 0).clientResult t3
      (iterate dpColStep dpCtx curCount (0, curColsBase))).1 = curCount := by omega
  rw [hmC] at ht4_pres ht4_done
  exact ⟨ht4_pres, ht4_done, hcol_cost⟩

/-- Full functional specification and amortized memory-query cost of the Phase 1 snapshot loop
`iterate phase1Step` starting from any state `s1` agreeing with `encodeTemporalCSR 𝒢 k` below
`tmpWorkBase n T (totalArcs 𝒢)`. -/
theorem phase1_spec_and_cost {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj]
    [∀ t, Fintype (𝒢.snapshot t).ConnectedComponent]
    (hT : 1 ≤ T) (hBip : 𝒢.IsAlwaysBipartite) {k : ℕ}
    (hcomp : ∀ t : Fin T, Fintype.card (𝒢.snapshot t).ConnectedComponent ≤ k)
    {s1 : Memory.State}
    (hbelow0 : ∀ a < tmpWorkBase n T (totalArcs 𝒢),
      s1.mem a = (Memory.State.init (encodeTemporalCSR 𝒢 k)).mem a) :
    let M := totalArcs 𝒢
    let S := 2 ^ k
    let Sn := S * n
    let Tn := T * n
    let arcBase := 5 + T * (n + 1)
    let ph1Ctx := ((((n, k), (M, S)), (Sn, Tn)),
      ((arcBase, (tmpCompBase n T M, tmpColBase n T M)),
        ((tmpQueueBase n T M, tmpBitsBase n T M), tmpNumColsBase n T M)))
    let ph1Init := (((0, 5), ((tmpAllColsBase n T M, tmpDpBBase n T M S),
      tmpDpPredBase n T M S)), ((tmpAllColsBase n T M, tmpDpBBase n T M S), 0))
    let ph1Res := (Memory.spec 0).clientResult s1 (iterate phase1Step ph1Ctx T ph1Init)
    let s2 := (Memory.spec 0).clientState s1 (iterate phase1Step ph1Ctx T ph1Init)
    ph1Res.2.2 = 2 ^ Fintype.card (𝒢.snapshot ⟨T - 1, by omega⟩).ConnectedComponent ∧
    Phase1Result 𝒢 hBip k s2 ∧
    memoryCost (iterate phase1Step ph1Ctx T ph1Init) s1 ≤
      T * (11 * n + 1 + (6 * n + 2) * S + (2 * n + 3) * S * S) + 5 * M := by
  unfold Phase1Result
  dsimp only
  rw [tmpWorkBase_eq_add] at hbelow0
  rw [tmpCompBase_eq_workBase, tmpColBase_eq_workBase_add, tmpQueueBase_eq_workBase_add,
    tmpBitsBase_eq_workBase_add, tmpNumColsBase_eq_workBase_add, tmpAllColsBase_eq_workBase_add,
    tmpDpBBase_eq_workBase_add, tmpDpPredBase_eq_workBase_add, tmpWorkBase_eq_add]
  let M := totalArcs 𝒢
  let S := 2 ^ k
  let Sn := S * n
  let TS := T * S
  let TSn := TS * n
  let Tn := T * n
  let arcBase := 5 + T * (n + 1)
  let workBase := arcBase + M
  let compBase := workBase
  let colBase := workBase + n
  let queueBase := workBase + 2 * n
  let bitsBase := workBase + 3 * n
  let numColsBase := workBase + 4 * n
  let allColsBase := workBase + 4 * n + T
  let dpBBase := allColsBase + TSn
  let dpPredBase := dpBBase + TS
  let ph1Ctx := ((((n, k), (M, S)), (Sn, Tn)),
    ((arcBase, (compBase, colBase)), ((queueBase, bitsBase), numColsBase)))
  let ph1Init := (((0, 5), ((allColsBase, dpBBase), dpPredBase)), ((allColsBase, dpBBase), 0))
  let s₀ := Memory.State.init (encodeTemporalCSR 𝒢 k)
  let cCount (t : Fin T) : ℕ := 2 ^ Fintype.card (𝒢.snapshot t).ConnectedComponent
  have hS_pos : 1 ≤ S := Nat.one_le_pow k 2 (by decide)
  have hcCount_pos : ∀ t : Fin T, 0 < cCount t := fun t => Nat.two_pow_pos _
  have hcCount_le : ∀ t : Fin T, cCount t ≤ S := fun t =>
    Nat.pow_le_pow_right (by decide) (hcomp t)
  have hdpB_eq : dpBBase = allColsBase + TSn := rfl
  have hdpPred_eq : dpPredBase = dpBBase + TS := rfl
  have hM_eq : M = snapArcBase 𝒢 T := totalArcs_eq_snapArcBase 𝒢
  let Ph1Inv : ℕ → (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)) → Memory.State → Prop :=
    fun rem st t' =>
      st.1.1.1 + rem = T ∧
      st.1.1.2 = 5 + st.1.1.1 * (n + 1) ∧
      st.1.2.1.1 = allColsBase + st.1.1.1 * Sn ∧
      st.1.2.1.2 = dpBBase + st.1.1.1 * S ∧
      st.1.2.2 = dpPredBase + st.1.1.1 * S ∧
      (∀ a < workBase, t'.mem a = s₀.mem a) ∧
      (∀ (_ : 0 < st.1.1.1) (_ : st.1.1.1 ≤ T),
        st.2.1.1 = allColsBase + (st.1.1.1 - 1) * Sn ∧
        st.2.1.2 = dpBBase + (st.1.1.1 - 1) * S ∧
        st.2.2 = cCount ⟨st.1.1.1 - 1, by omega⟩) ∧
      ∀ (i : ℕ) (hiT : i < T), i < st.1.1.1 →
        let ti : Fin T := ⟨i, hiT⟩
        ColoringsAt (𝒢.snapshot ti) (cCount ti) (allColsBase + i * Sn) t' ∧
        (∀ m < cCount ti,
          t'.mem (dpBBase + i * S + m) =
            dpTable 𝒢 hBip i hiT
              (fun v : Fin n => t'.mem (allColsBase + i * Sn + m * n + v.1) == 1)) ∧
        (0 < i → ∀ m < cCount ti,
          let prevTi : Fin T := ⟨i - 1, by omega⟩
          let pm := t'.mem (dpPredBase + i * S + m)
          pm < cCount prevTi ∧
          t'.mem (dpBBase + (i - 1) * S + pm) +
            hammingDist
              (fun v : Fin n => t'.mem (allColsBase + (i - 1) * Sn + pm * n + v.1) == 1)
              (fun v : Fin n => t'.mem (allColsBase + i * Sn + m * n + v.1) == 1) =
            t'.mem (dpBBase + i * S + m))
  let ph1Pot (tCur : ℕ) : ℕ :=
    ∑ i : Fin T, if tCur ≤ i.1 then 10 * (𝒢.snapshot i).edgeFinset.card else 0
  have hph1_step : ∀ rem st t', Ph1Inv (rem + 1) st t' →
      Ph1Inv rem ((Memory.spec 0).clientResult t' (phase1Step (ph1Ctx, st)))
        ((Memory.spec 0).clientState t' (phase1Step (ph1Ctx, st))) ∧
      memoryCost (phase1Step (ph1Ctx, st)) t' +
        ph1Pot ((Memory.spec 0).clientResult t' (phase1Step (ph1Ctx, st))).1.1.1 ≤
        (11 * n + 1 + (6 * n + 2) * S + (2 * n + 3) * S * S) + ph1Pot st.1.1.1 := by
    rintro rem ⟨⟨⟨t, offBase⟩, ⟨⟨curColsBase, curDpBase⟩, curPredBase⟩⟩,
      ⟨⟨prevColsBase, prevDpBase⟩, prevCount⟩⟩ t'
      ⟨hsum, hoff, hcc, hcdp, hcpr, hbelow, hprevSt, hdone⟩
    dsimp only at hsum hoff hcc hcdp hcpr hbelow hprevSt hdone
    have ht_lt : t < T := by omega
    let tf : Fin T := ⟨t, ht_lt⟩
    have hBip_t : (𝒢.snapshot tf).IsBipartite := (TemporalGraph.isAlwaysBipartite_iff.mp hBip) tf
    have hcsr_t : CSRAt (𝒢.snapshot tf) offBase arcBase (snapArcBase 𝒢 t) t' := by
      have h0 := csrAt_temporal_init 𝒢 k tf
      constructor
      · intro i hi
        have hmul : (t + 1) * (n + 1) ≤ T * (n + 1) := Nat.mul_le_mul_right _ (by omega)
        have hlt_w : offBase + i < workBase := by
          rw [hoff]
          have : t * (n + 1) + i < (t + 1) * (n + 1) := by nlinarith
          omega
        rw [hbelow _ hlt_w, hoff]; exact h0.1 i hi
      · intro u j hj
        have hcur_lt : csrOffset (𝒢.snapshot tf) u.1 + j <
            2 * (𝒢.snapshot tf).edgeFinset.card := by
          have h1 := csrOffset_succ (𝒢.snapshot tf) u
          have h2 := csrOffset_mono (𝒢.snapshot tf) (show u.1 + 1 ≤ n by omega)
          have h3 := csrOffset_top (𝒢.snapshot tf)
          omega
        have harc_lt : snapArcBase 𝒢 t + csrOffset (𝒢.snapshot tf) u.1 + j < M := by
          have h1 : snapArcBase 𝒢 (t + 1) =
              snapArcBase 𝒢 t + 2 * (𝒢.snapshot tf).edgeFinset.card := snapArcBase_succ 𝒢 tf
          have h2 := snapArcBase_mono 𝒢 (show t + 1 ≤ T by omega)
          omega
        rw [hbelow _ (by dsimp only [arcBase]; omega)]
        exact h0.2 u j hj
    have hM_t : snapArcBase 𝒢 t + 2 * (𝒢.snapshot tf).edgeFinset.card ≤ M := by
      have h1 : snapArcBase 𝒢 (t + 1) =
          snapArcBase 𝒢 t + 2 * (𝒢.snapshot tf).edgeFinset.card := snapArcBase_succ 𝒢 tf
      have h2 := snapArcBase_mono 𝒢 (show t + 1 ≤ T by omega)
      omega
    have hoff_disj : offBase + (n + 1) ≤ compBase := by
      have hmul : (t + 1) * (n + 1) ≤ T * (n + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [hoff]
      have : t * (n + 1) + (n + 1) = (t + 1) * (n + 1) := by ring
      omega
    obtain ⟨hbfs, hbfs_cost⟩ := bipartiteBFSProg_spec_and_cost (𝒢.snapshot tf) hBip_t hcsr_t hM_t
      (compBase := compBase) (colBase := colBase) (queueBase := queueBase)
      hoff_disj (by dsimp only [arcBase]; omega) (by omega) (by omega)
    set numComp := (Memory.spec 0).clientResult t'
      (bipartiteBFSProg (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)))
    set t1 := (Memory.spec 0).clientState t'
      (bipartiteBFSProg (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)))
    have hnc_eq : numComp = Fintype.card (𝒢.snapshot tf).ConnectedComponent :=
      (BFSResult.card_components_eq hbfs).symm
    have hnc_le_k : numComp ≤ k := hnc_eq ▸ hcomp tf
    have hnc_le_n : numComp ≤ n := hbfs.1
    have hpow_eq : 2 ^ numComp = cCount tf := by dsimp only [cCount]; rw [hnc_eq]
    have hpow_le_S : cCount tf ≤ S := hcCount_le tf
    obtain ⟨hpow_res, hpow_st, hpow_cost⟩ := pow2Prog_spec numComp t1
    have ht1_pres : ∀ a, a < compBase ∨ queueBase + n ≤ a → t1.mem a = t'.mem a := fun a ha =>
      preservesAt_bipartiteBFSProg (a := a)
        (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) t'
    set t2 : Memory.State := ⟨Function.update t1.mem (numColsBase + t) (cCount tf), t1.frontier⟩
    have ht2_pres : ∀ a, a < compBase ∨ allColsBase ≤ a → t2.mem a = t'.mem a := fun a ha => by
      have hne : a ≠ numColsBase + t := by omega
      change Function.update t1.mem (numColsBase + t) (cCount tf) a = t'.mem a
      rw [Function.update_of_ne hne]
      exact ht1_pres a (by omega)
    have hbfs2 : BFSResult (𝒢.snapshot tf) numComp compBase colBase t2 := by
      have hmem_cc : ∀ a < queueBase, t2.mem a = t1.mem a := fun a ha => by
        change Function.update t1.mem (numColsBase + t) (cCount tf) a = t1.mem a
        rw [Function.update_of_ne (by omega)]
      refine ⟨hbfs.1,
        fun v => by rw [hmem_cc _ (by omega)]; exact hbfs.2.1 v,
        fun c hc => let ⟨r, hr⟩ := hbfs.2.2.1 c hc
          ⟨r, by rw [hmem_cc _ (by omega)]; exact hr⟩,
        fun u v => by rw [hmem_cc _ (by omega), hmem_cc _ (by omega)]; exact hbfs.2.2.2.1 u v,
        fun v => by rw [hmem_cc _ (by omega)]; exact hbfs.2.2.2.2.1 v,
        fun u v huv => by
          rw [hmem_cc _ (by omega), hmem_cc _ (by omega)]; exact hbfs.2.2.2.2.2 u v huv⟩
    have hcurCols_ge : bitsBase + numComp ≤ curColsBase := by rw [hcc]; omega
    obtain ⟨hcols_t0, henum_cost0, _⟩ :=
      enumColoringsProg_spec_and_cost (𝒢.snapshot tf) hBip_t hbfs2
      (bitsBase := bitsBase) (outBase := curColsBase) (by omega) (by omega) hcurCols_ge
    set t3 := (Memory.spec 0).clientState t2
      (enumColoringsProg (((n, numComp, cCount tf), (compBase, colBase)),
        (bitsBase, curColsBase)))
    have hcols_t : ColoringsAt (𝒢.snapshot tf) (cCount tf) curColsBase t3 := by
      dsimp only [t3]; rw [← hpow_eq]; exact hcols_t0
    have henum_cost : memoryCost
        (enumColoringsProg (((n, numComp, cCount tf), (compBase, colBase)),
          (bitsBase, curColsBase))) t2 ≤
        numComp + (1 + 4 * n + 2 * numComp) * 2 ^ numComp := by
      rw [← hpow_eq]; exact henum_cost0
    have ht3_pres : ∀ a, a < compBase ∨
        (allColsBase ≤ a ∧ (a < curColsBase ∨ curColsBase + cCount tf * n ≤ a)) →
        t3.mem a = t'.mem a := by
      intro a ha
      have h1 : t3.mem a = t2.mem a := preservesAt_enumColoringsProg (a := a)
        (by dsimp only; omega)
        (by dsimp only; exact ha.elim (fun h => Or.inl (by rw [hcc]; omega)) (fun ⟨_, h⟩ => h)) t2
      exact h1.trans (ht2_pres a (ha.imp id fun h => h.1))
    have hpot_step : ph1Pot t = ph1Pot (t + 1) + 10 * (𝒢.snapshot tf).edgeFinset.card := by
      dsimp only [ph1Pot]
      have hpt : ∀ i : Fin T,
          (if t ≤ i.1 then 10 * (𝒢.snapshot i).edgeFinset.card else 0) =
          (if t + 1 ≤ i.1 then 10 * (𝒢.snapshot i).edgeFinset.card else 0) +
          (if i = tf then 10 * (𝒢.snapshot tf).edgeFinset.card else 0) := by
        intro i
        by_cases hi : i = tf
        · subst hi; simp [tf]
        · have hne : i.1 ≠ t := fun h => hi (Fin.ext h)
          by_cases hle : t ≤ i.1
          · have hle' : t + 1 ≤ i.1 := by omega
            simp [hi, hle, hle']
          · have hnot' : ¬ t + 1 ≤ i.1 := by omega
            simp [hi, hle, hnot']
      simp_rw [hpt, Finset.sum_add_distrib]
      simp
    have hbase_cost : 1 + (9 * n + 10 * (𝒢.snapshot tf).edgeFinset.card) + numComp +
        (numComp + (1 + 4 * n + 2 * numComp) * 2 ^ numComp) ≤
        10 * (𝒢.snapshot tf).edgeFinset.card + (11 * n + 1 + (6 * n + 1) * S) := by
      have h1 : (1 + 4 * n + 2 * numComp) * 2 ^ numComp ≤ (6 * n + 1) * S := by
        calc (1 + 4 * n + 2 * numComp) * 2 ^ numComp
            ≤ (6 * n + 1) * 2 ^ numComp := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (6 * n + 1) * S := Nat.mul_le_mul_left _ (by rw [hpow_eq]; exact hpow_le_S)
      omega
    have ht_Sn_le : t * Sn + cCount tf * n ≤ TSn := by
      have h1 : cCount tf * n ≤ Sn := by dsimp only [Sn]; exact Nat.mul_le_mul_right n hpow_le_S
      have h2 : (t + 1) * Sn ≤ TSn := by
        have h3 : (t + 1) * (S * n) ≤ T * (S * n) := Nat.mul_le_mul_right _ (by omega)
        calc (t + 1) * Sn = (t + 1) * (S * n) := rfl
          _ ≤ T * (S * n) := h3
          _ = TSn := by dsimp only [TSn, TS]; ring
      have h4 : (t + 1) * Sn = t * Sn + Sn := by ring
      omega
    have ht_S_le : t * S + cCount tf ≤ TS := by
      have h1 : (t + 1) * S ≤ TS := Nat.mul_le_mul_right S (by omega)
      have h2 : (t + 1) * S = t * S + S := by ring
      omega
    have hpow_le_S' : 2 ^ numComp ≤ S := hpow_eq.symm ▸ hpow_le_S
    by_cases ht0 : t = 0
    · subst ht0
      obtain ⟨hph_res, hph_st, hph_mc⟩ := phase1Step_eval_zero (k := k) (S := S) (Sn := Sn)
        (costCap := Tn) (bitsBase := bitsBase) (numColsBase := numColsBase)
        (curColsBase := curColsBase) (curDpBase := curDpBase) (curPredBase := curPredBase)
        (prevColsBase := prevColsBase) (prevDpBase := prevDpBase) (prevCount := prevCount)
        t' hnc_le_k hpow_le_S'
      rw [hpow_eq] at hph_res hph_st hph_mc
      have hfill_cost := memoryCost_fillRange_le ((curDpBase, 0), cCount tf) t3
      set t4 := (Memory.spec 0).clientState t3 (fillRange ((curDpBase, 0), cCount tf))
      have ht4_fill : ∀ m < cCount tf, t4.mem (curDpBase + m) = 0 := fun m hm =>
        (fillRange_spec curDpBase 0 (cCount tf) t3).1 m hm
      have ht4_pres : ∀ a, a < curDpBase ∨ curDpBase + cCount tf ≤ a → t4.mem a = t3.mem a :=
        fun a ha => (fillRange_spec curDpBase 0 (cCount tf) t3).2 a ha
      have hcols4 : ColoringsAt (𝒢.snapshot tf) (cCount tf) curColsBase t4 :=
        hcols_t.of_mem_eq fun m hm v => by
          refine ht4_pres _ (Or.inl ?_)
          have h1 : (m + 1) * n ≤ cCount tf * n := Nat.mul_le_mul_right n (by omega)
          have h2 : m * n + v.1 < cCount tf * n := by
            have : (m + 1) * n = m * n + n := by ring
            omega
          rw [hcc, hcdp, hdpB_eq]; omega
      change Ph1Inv rem ((Memory.spec 0).clientResult t' (phase1Step (ph1Ctx, _)))
        ((Memory.spec 0).clientState t' (phase1Step (ph1Ctx, _))) ∧ _
      dsimp only [ph1Ctx]
      rw [hph_res, hph_st, hph_mc]
      dsimp only [Ph1Inv]
      refine ⟨⟨by omega, by rw [hoff]; ring, by rw [hcc]; ring, by rw [hcdp]; ring,
        by rw [hcpr]; ring, fun a ha => ?_,
        fun _ _ => ⟨by simpa using hcc, by simpa using hcdp, rfl⟩,
        fun i hiT hi => ?_⟩, ?_⟩
      · have h1 := ht4_pres a (Or.inl (by rw [hcdp, hdpB_eq]; omega))
        have h2 := ht3_pres a (Or.inl (by omega))
        exact (h1.trans h2).trans (hbelow a ha)
      · have hi0 : i = 0 := by omega
        subst hi0
        refine ⟨by simpa [hcc] using hcols4, fun m hm => ?_, fun h => absurd h (Nat.lt_irrefl _)⟩
        rw [dpTable_zero]
        simpa [hcdp] using ht4_fill m hm
      · rw [Nat.zero_add] at hpot_step
        rw [hpot_step]
        have h6n : (6 * n + 1) * S + S = (6 * n + 2) * S := by ring
        have h2 : 0 ≤ (2 * n + 3) * S * S := Nat.zero_le _
        dsimp only [t3, t2, t1, numComp] at hfill_cost henum_cost hpow_cost hbfs_cost hbase_cost ⊢
        omega
    · obtain ⟨hpc_eq, hpdp_eq, hpcnt_eq⟩ := hprevSt (by omega) (by omega)
      have hpc_guard : 0 < prevCount ∧ prevCount ≤ S := by
        rw [hpcnt_eq]; exact ⟨hcCount_pos _, hcCount_le _⟩
      obtain ⟨hph_res, hph_st, hph_mc⟩ := phase1Step_eval_pos (k := k) (S := S) (Sn := Sn)
        (costCap := Tn) (bitsBase := bitsBase) (numColsBase := numColsBase)
        (curColsBase := curColsBase) (curDpBase := curDpBase) (curPredBase := curPredBase)
        (prevColsBase := prevColsBase) (prevDpBase := prevDpBase) (prevCount := prevCount)
        t' ht0 hnc_le_k hpow_le_S' hpc_guard
      rw [hpow_eq] at hph_res hph_st hph_mc
      let dpCtx := (((n, prevCount), Tn),
        ((prevDpBase, prevColsBase), (curDpBase, curPredBase)))
      let prevTf : Fin T := ⟨t - 1, by omega⟩
      have hprev_done := hdone (t - 1) (by omega) (by omega)
      have ht_step_Sn : (t - 1) * Sn + Sn = t * Sn := by
        have ht1 : t - 1 + 1 = t := by omega
        calc (t - 1) * Sn + Sn = (t - 1 + 1) * Sn := by ring
          _ = t * Sn := by rw [ht1]
      have ht_step_S : (t - 1) * S + S = t * S := by
        have ht1 : t - 1 + 1 = t := by omega
        calc (t - 1) * S + S = (t - 1 + 1) * S := by ring
          _ = t * S := by rw [ht1]
      have ht3_prevCols : ∀ m < prevCount, ∀ v : Fin n,
          t3.mem (prevColsBase + m * n + v.1) = t'.mem (prevColsBase + m * n + v.1) := by
        intro m hm v
        refine ht3_pres _ (Or.inr ⟨by rw [hpc_eq]; omega, Or.inl ?_⟩)
        have h1 : (m + 1) * n ≤ Sn := by dsimp only [Sn]; exact Nat.mul_le_mul_right n (by omega)
        have h2 : (m + 1) * n = m * n + n := by ring
        rw [hpc_eq, hcc]; omega
      have ht3_prevDp : ∀ m < prevCount,
          t3.mem (prevDpBase + m) = t'.mem (prevDpBase + m) := by
        intro m hm
        refine ht3_pres _ (Or.inr ⟨by rw [hpdp_eq, hdpB_eq]; omega, Or.inr ?_⟩)
        rw [hpdp_eq, hcc, hdpB_eq]; omega
      have hprev_cap : ∀ m < prevCount, t3.mem (prevDpBase + m) ≤ Tn := by
        intro m hm
        rw [ht3_prevDp m hm, hpdp_eq]
        have hm' : m < cCount prevTf := hpcnt_eq ▸ hm
        rw [hprev_done.2.1 m hm']
        have hle := dpTable_le_mul 𝒢 hBip (t - 1) (by omega)
          (fun v : Fin n => t'.mem (allColsBase + (t - 1) * Sn + m * n + v.1) == 1)
        have hmul : (t - 1) * n ≤ Tn := Nat.mul_le_mul_right n (by omega)
        omega
      have hprev_cols_t3 :
          ColoringsAt (𝒢.snapshot ⟨t - 1, by omega⟩) prevCount prevColsBase t3 := by
        rw [hpc_eq, hpcnt_eq]
        exact hprev_done.1.of_mem_eq fun m hm v => by
          rw [← hpc_eq]; exact ht3_prevCols m (hpcnt_eq.symm ▸ hm) v
      have hprev_dp_t3 : ∀ j < prevCount,
          t3.mem (prevDpBase + j) =
            dpTable 𝒢 hBip (t - 1) (by omega)
              (fun v : Fin n => t3.mem (prevColsBase + j * n + v.1) == 1) := by
        intro j hj
        rw [ht3_prevDp j hj, hpdp_eq, hprev_done.2.1 j (hpcnt_eq ▸ hj)]
        congr 1; funext v; rw [ht3_prevCols j hj v, hpc_eq]
      obtain ⟨ht4_pres, ht4_done, hcol_cost⟩ := phase1_dp_col_loop 𝒢 hBip (by omega) ht_lt
        (costCap := Tn) (curDpBase := curDpBase) (curPredBase := curPredBase)
        hpc_guard.1 (by rw [hcc, hcdp, hdpB_eq]; omega)
        (by
          have h1 : prevCount * n ≤ Sn := Nat.mul_le_mul_right n hpc_guard.2
          rw [hpc_eq, hcdp, hdpB_eq]; omega)
        (by rw [hpdp_eq, hcdp]; omega)
        (by rw [hcdp, hcpr, hdpPred_eq]; omega)
        hprev_cols_t3 hprev_dp_t3 hprev_cap hcols_t.1
      set t4 := (Memory.spec 0).clientState t3
        (iterate dpColStep dpCtx (cCount tf) (0, curColsBase))
      have hmem_t : ∀ m < cCount tf, ∀ v : Fin n,
          t4.mem (curColsBase + m * n + v.1) = t3.mem (curColsBase + m * n + v.1) := by
        intro m hm v
        have h1 : (m + 1) * n ≤ cCount tf * n := Nat.mul_le_mul_right n (by omega)
        have h2 : (m + 1) * n = m * n + n := by ring
        refine ht4_pres _ (Or.inl ?_) (Or.inl ?_)
        · rw [hcc, hcdp, hdpB_eq]; omega
        · rw [hcc, hcpr, hdpPred_eq, hdpB_eq]; omega
      have hcols4 : ColoringsAt (𝒢.snapshot tf) (cCount tf) curColsBase t4 :=
        hcols_t.of_mem_eq hmem_t
      have ht4_old : ∀ a, a < workBase ∨
          (allColsBase ≤ a ∧ a < curColsBase) ∨
          (dpBBase ≤ a ∧ a < curDpBase) ∨
          (dpPredBase ≤ a ∧ a < curPredBase) → t4.mem a = t'.mem a := by
        intro a ha
        have h1 : t4.mem a = t3.mem a := by
          rcases ha with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h1', h⟩
          · exact ht4_pres a
              (Or.inl (by rw [hcdp, hdpB_eq]; omega))
              (Or.inl (by rw [hcpr, hdpPred_eq, hdpB_eq]; omega))
          · exact ht4_pres a
              (Or.inl (by rw [hcc] at h; rw [hcdp, hdpB_eq]; omega))
              (Or.inl (by rw [hcc] at h; rw [hcpr, hdpPred_eq, hdpB_eq]; omega))
          · exact ht4_pres a (Or.inl h)
              (Or.inl (by rw [hcdp] at h; rw [hcpr, hdpPred_eq]; omega))
          · exact ht4_pres a
              (Or.inr (by rw [hdpPred_eq] at h1'; rw [hcdp]; omega))
              (Or.inl h)
        have h2 : t3.mem a = t'.mem a := by
          rcases ha with h | ⟨h1', h2'⟩ | ⟨h1', _⟩ | ⟨h1', _⟩
          · exact ht3_pres a (Or.inl (by omega))
          · exact ht3_pres a (Or.inr ⟨h1', Or.inl h2'⟩)
          · exact ht3_pres a (Or.inr ⟨by rw [hdpB_eq] at h1'; omega,
              Or.inr (by rw [hcc]; rw [hdpB_eq] at h1'; omega)⟩)
          · exact ht3_pres a (Or.inr ⟨by rw [hdpPred_eq, hdpB_eq] at h1'; omega,
              Or.inr (by rw [hcc]; rw [hdpPred_eq, hdpB_eq] at h1'; omega)⟩)
        exact h1.trans h2
      change Ph1Inv rem ((Memory.spec 0).clientResult t' (phase1Step (ph1Ctx, _)))
        ((Memory.spec 0).clientState t' (phase1Step (ph1Ctx, _))) ∧ _
      dsimp only [ph1Ctx]
      rw [hph_res, hph_st, hph_mc]
      dsimp only [Ph1Inv]
      refine ⟨⟨by omega, by rw [hoff]; ring, by rw [hcc]; ring, by rw [hcdp]; ring,
        by rw [hcpr]; ring,
        fun a ha => (ht4_old a (Or.inl ha)).trans (hbelow a ha),
        fun _ _ => ⟨by simpa using hcc, by simpa using hcdp, by simp [tf]⟩,
        fun i hiT hi => ?_⟩, ?_⟩
      · by_cases hilt : i < t
        · have hold := hdone i hiT hilt
          have hmem_col : ∀ m < cCount ⟨i, by omega⟩, ∀ v : Fin n,
              t4.mem (allColsBase + i * Sn + m * n + v.1) =
                t'.mem (allColsBase + i * Sn + m * n + v.1) := by
            intro m hm v
            refine ht4_old _ (Or.inr (Or.inl ⟨by omega, ?_⟩))
            have h1 : (m + 1) * n ≤ Sn := by
              dsimp only [Sn]
              exact Nat.mul_le_mul_right n (Nat.lt_of_lt_of_le hm (hcCount_le _))
            have h2 : (m + 1) * n = m * n + n := by ring
            have h3 : (i + 1) * Sn ≤ t * Sn := Nat.mul_le_mul_right Sn (by omega)
            have h4 : (i + 1) * Sn = i * Sn + Sn := by ring
            rw [hcc]; omega
          have hmem_dp : ∀ m < cCount ⟨i, by omega⟩,
              t4.mem (dpBBase + i * S + m) = t'.mem (dpBBase + i * S + m) := by
            intro m hm
            refine ht4_old _ (Or.inr (Or.inr (Or.inl ⟨by omega, ?_⟩)))
            have hmS : m < S := Nat.lt_of_lt_of_le hm (hcCount_le _)
            have h1 : (i + 1) * S ≤ t * S := Nat.mul_le_mul_right S (by omega)
            have h2 : (i + 1) * S = i * S + S := by ring
            rw [hcdp]; omega
          have hmem_pr : ∀ m < cCount ⟨i, by omega⟩,
              t4.mem (dpPredBase + i * S + m) = t'.mem (dpPredBase + i * S + m) := by
            intro m hm
            refine ht4_old _ (Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩)))
            have hmS : m < S := Nat.lt_of_lt_of_le hm (hcCount_le _)
            have h1 : (i + 1) * S ≤ t * S := Nat.mul_le_mul_right S (by omega)
            have h2 : (i + 1) * S = i * S + S := by ring
            rw [hcpr]; omega
          refine ⟨hold.1.of_mem_eq hmem_col, fun m hm => ?_, fun hi0 m hm => ?_⟩
          · rw [hmem_dp m hm]
            convert hold.2.1 m hm using 2
            funext v; rw [hmem_col m hm v]
          · rw [hmem_pr m hm, hmem_dp m hm]
            obtain ⟨hpm_lt, hpm_eq⟩ := hold.2.2 hi0 m hm
            have hmem_prev_dp : t4.mem (dpBBase + (i - 1) * S + t'.mem (dpPredBase + i * S + m)) =
                t'.mem (dpBBase + (i - 1) * S + t'.mem (dpPredBase + i * S + m)) := by
              refine ht4_old _ (Or.inr (Or.inr (Or.inl ⟨by omega, ?_⟩)))
              have hmS : t'.mem (dpPredBase + i * S + m) < S :=
                Nat.lt_of_lt_of_le hpm_lt (hcCount_le _)
              have hi1 : i * S ≤ t * S := Nat.mul_le_mul_right S (by omega)
              have hi2 : (i - 1) * S + S = i * S := by
                have : i - 1 + 1 = i := by omega
                calc (i - 1) * S + S = (i - 1 + 1) * S := by ring
                  _ = i * S := by rw [this]
              rw [hcdp]; omega
            have hmem_prev_col : ∀ v : Fin n,
                t4.mem (allColsBase + (i - 1) * Sn +
                    t'.mem (dpPredBase + i * S + m) * n + v.1) =
                  t'.mem (allColsBase + (i - 1) * Sn +
                    t'.mem (dpPredBase + i * S + m) * n + v.1) := by
              intro v
              refine ht4_old _ (Or.inr (Or.inl ⟨by omega, ?_⟩))
              have h1 : (t'.mem (dpPredBase + i * S + m) + 1) * n ≤ Sn := by
                dsimp only [Sn]
                exact Nat.mul_le_mul_right n (Nat.lt_of_lt_of_le hpm_lt (hcCount_le _))
              have h2 : (t'.mem (dpPredBase + i * S + m) + 1) * n =
                  t'.mem (dpPredBase + i * S + m) * n + n := by ring
              have hi1 : i * Sn ≤ t * Sn := Nat.mul_le_mul_right Sn (by omega)
              have hi2 : (i - 1) * Sn + Sn = i * Sn := by
                have : i - 1 + 1 = i := by omega
                calc (i - 1) * Sn + Sn = (i - 1 + 1) * Sn := by ring
                  _ = i * Sn := by rw [this]
              rw [hcc]; omega
            refine ⟨hpm_lt, ?_⟩
            rw [hmem_prev_dp]
            convert hpm_eq using 2
            congr 1
            · funext v; rw [hmem_prev_col v]
            · funext v; rw [hmem_col m hm v]
        · have hit : i = t := by omega
          subst i
          refine ⟨by simpa [hcc] using hcols4, fun m hm => ?_, fun _ m hm => ?_⟩
          · obtain ⟨_, hdp_m, _⟩ := ht4_done m hm
            rw [← hcdp, hdp_m]
            congr 1; funext v; rw [← hcc, hmem_t m hm v]
          · obtain ⟨hpm_lt, _, hpm_eq⟩ := ht4_done m hm
            set pm := t4.mem (curPredBase + m)
            have hpm_lt' : pm < cCount prevTf := hpcnt_eq ▸ hpm_lt
            have hmem_pdp : t4.mem (dpBBase + (t - 1) * S + pm) =
                t3.mem (prevDpBase + pm) := by
              rw [← hpdp_eq]
              have hpmS : pm < S := Nat.lt_of_lt_of_le hpm_lt' (hcCount_le _)
              exact ht4_pres _ (Or.inl (by rw [hpdp_eq, hcdp]; omega))
                (Or.inl (by rw [hpdp_eq, hcpr, hdpPred_eq]; omega))
            have hmem_pcol : ∀ v : Fin n,
                t4.mem (allColsBase + (t - 1) * Sn + pm * n + v.1) =
                  t3.mem (prevColsBase + pm * n + v.1) := by
              intro v
              rw [← hpc_eq]
              have h1 : (pm + 1) * n ≤ Sn := by
                dsimp only [Sn]
                exact Nat.mul_le_mul_right n (Nat.lt_of_lt_of_le hpm_lt' (hcCount_le _))
              have h2 : (pm + 1) * n = pm * n + n := by ring
              exact ht4_pres _ (Or.inl (by rw [hpc_eq, hcdp, hdpB_eq]; omega))
                (Or.inl (by rw [hpc_eq, hcpr, hdpPred_eq, hdpB_eq]; omega))
            rw [← hcpr, ← hcdp]
            refine ⟨hpm_lt', ?_⟩
            change t4.mem (dpBBase + (t - 1) * S + pm) +
                hammingDist
                  (fun v : Fin n => t4.mem (allColsBase + (t - 1) * Sn + pm * n + v.1) == 1)
                  (fun v : Fin n => t4.mem (allColsBase + t * Sn + m * n + v.1) == 1) =
                t4.mem (curDpBase + m)
            rw [hmem_pdp]
            convert hpm_eq using 2
            congr 1
            · funext v; rw [hmem_pcol v]
            · funext v; rw [← hcc, hmem_t m hm v]
      · rw [hpot_step]
        have h6n : (6 * n + 1) * S + S = (6 * n + 2) * S := by ring
        have hcol_le : ((2 * n + 1) * prevCount + 2) * cCount tf ≤ (2 * n + 3) * S * S := by
          have h1 : (2 * n + 1) * prevCount + 2 ≤ (2 * n + 3) * S := by
            have hle1 : (2 * n + 1) * prevCount ≤ (2 * n + 1) * S :=
              Nat.mul_le_mul_left _ hpc_guard.2
            have hle2 : 2 ≤ 2 * S := Nat.mul_le_mul_left 2 hS_pos
            have hring : (2 * n + 1) * S + 2 * S = (2 * n + 3) * S := by ring
            omega
          calc ((2 * n + 1) * prevCount + 2) * cCount tf
              ≤ ((2 * n + 3) * S) * S := Nat.mul_le_mul h1 hpow_le_S
            _ = (2 * n + 3) * S * S := by ring
        dsimp only [t3, t2, t1, dpCtx, numComp]
          at hcol_cost henum_cost hpow_cost hbfs_cost hbase_cost ⊢
        omega
  have hph1_init : Ph1Inv T ph1Init s1 :=
    ⟨Nat.zero_add T, by simp [ph1Init], by simp [ph1Init], by simp [ph1Init], by simp [ph1Init],
      hbelow0, fun h _ => absurd h (Nat.lt_irrefl _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  have hph1_final := iterate_invariant_of phase1Step ph1Ctx Ph1Inv
    (fun rem st t' hi => (hph1_step rem st t' hi).1) (n := T) (a := ph1Init) (s := s1) hph1_init
  have hph1_cost := memoryCost_iterate_le_potential phase1Step ph1Ctx Ph1Inv
    (fun st _ => ph1Pot st.1.1.1) (11 * n + 1 + (6 * n + 2) * S + (2 * n + 3) * S * S)
    hph1_step T ph1Init s1 hph1_init
  have hpot0 : ph1Pot 0 = 5 * M := by
    dsimp only [ph1Pot, M]
    rw [totalArcs_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp; ring
  obtain ⟨hsumF, _, _, _, _, _, hprevF, hdoneF⟩ := hph1_final
  have htF : ((Memory.spec 0).clientResult s1 (iterate phase1Step ph1Ctx T ph1Init)).1.1.1 = T := by
    omega
  have hlast := (hprevF (by omega) (by omega)).2.2
  simp only [htF] at hlast
  refine ⟨hlast, fun i hi => hdoneF i hi (by omega), ?_⟩
  rw [← hpot0]
  have hcomm : (11 * n + 1 + (6 * n + 2) * S + (2 * n + 3) * S * S) * T =
      T * (11 * n + 1 + (6 * n + 2) * S + (2 * n + 3) * S * S) := by ring
  simpa only [hcomm] using hph1_cost

end Papers.arxiv_2511_20338
