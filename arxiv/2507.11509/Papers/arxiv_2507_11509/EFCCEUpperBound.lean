module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.NFCCEUpperBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `NP`-Completeness for EFCCE (Theorem 2)

Implements the DP-variable integer LP emitter for **EFCCE** using `hasEFCCELPList_iff` and
`mem_NP_of_polyTime_LP`, completing the EFCCE part of Theorem 2 (`theo:Correlated-NPCom`).
-/

public section

namespace Papers.arxiv_2507_11509

open Finset Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 3. Integer LP Emitter and `NP`-Completeness for EFCCE -/

/-- Scaled `x_r` coefficient in the EFCCE Bellman constraint `(i, I, h)`. -/
@[expose] def efcceBellmanXCoeff (G : EFG) (i I : ℕ) (h : List (ℕ × ℕ)) (raw : RawProfile) : ℤ :=
  ((List.range G.nodes.length).map fun v =>
    if G.isLeaf v && decide (G.playerHistoryFast i v = h) && rawMatchesEFCCE G raw i I v then
      G.scaledLeafPayoff v i
    else 0).sum

/-- Scaled `x_r` coefficient in the EFCCE root inequality for `(i, I)`. -/
@[expose] def efcceRootXCoeff (G : EFG) (i I : ℕ) (raw : RawProfile) : ℤ :=
  -((List.range G.nodes.length).map fun v =>
    if G.isLeaf v && G.descendantOfInfoSetFast i I v && rawMatchesNode G raw v then
      G.scaledLeafPayoff v i
    else 0).sum

/-- Single Bellman LP row for EFCCE at `(i, I, I', a')`. -/
@[expose] def efcceBellmanRow (G : EFG) (S : List RawProfile) (i I I' a' : ℕ) : LinearInequality :=
  let h := G.infoSetHistoryFast i I' ++ [(I', a')]
  ⟨(S.map fun raw => efcceBellmanXCoeff G i I h raw) ++
    bellmanThetaBlock G i h (i, I) I' (allISPair G), 0⟩

/-- Single root LP row for EFCCE at `(i, I)`. -/
@[expose] def efcceRootRow (G : EFG) (S : List RawProfile) (i I : ℕ) : LinearInequality :=
  ⟨(S.map fun raw => efcceRootXCoeff G i I raw) ++
    ((allISPair G).map fun q => if decide (q = ((i, I), I)) then (1 : ℤ) else 0), 0⟩

/-- Bellman LP rows for EFCCE at `(i, I, I')` (empty unless `I ≤ I'`). -/
@[expose] def efcceRowsI' (G : EFG) (S : List RawProfile) (i I I' : ℕ) : List LinearInequality :=
  if G.infoSetLeFast i I I' then
    (List.range (G.arityFast i I')).map fun a' => efcceBellmanRow G S i I I' a'
  else []

/-- All EFCCE deviation LP rows at `(i, I)`. -/
@[expose] def efcceRowsI (G : EFG) (S : List RawProfile) (i I : ℕ) : List LinearInequality :=
  efcceRootRow G S i I :: ((G.infoSetsDedup i).map fun I' => efcceRowsI' G S i I I').flatten

/-- All EFCCE deviation LP rows for player `i`. -/
@[expose] def efcceRowsP (G : EFG) (S : List RawProfile) (i : ℕ) : List LinearInequality :=
  ((G.infoSetsDedup i).map fun I => efcceRowsI G S i I).flatten

/-- Full integer LP system for **EFCCE**. -/
@[expose] def efcceRows (inst : EFGInstance) (S : List RawProfile) : List LinearInequality :=
  let G := inst.game
  baseRows inst S ++
  ((List.range G.numPlayers).map fun i => efcceRowsP G S i).flatten

private theorem efcceBellmanXCoeff_cast_real {G : EFG} (hG : G.Valid) {raw : RawProfile}
    (hraw : rawProfileValid G raw = true) {i : Fin G.numPlayers} (I : G.InfoSet i)
    (h : List (ℕ × ℕ)) :
    (efcceBellmanXCoeff G i.1 I.1 h raw : ℝ) =
      (G.cpDenom : ℝ) *
        ∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
            G.indHistoryTuple (rawToPureProfile hG raw hraw) (G.efcceDevHistTuple I v.1) := by
  classical
  unfold efcceBellmanXCoeff
  rw [list_sum_map_range_cast_real, EFG.leaves_eq, Finset.sum_filter, Finset.sum_filter,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hleaf : G.isLeaf v.1 = true
  · simp only [hleaf, Bool.true_and, ↓reduceIte]
    rw [G.playerHistoryFast_eq_playerHistory hG.1 v.2]
    by_cases hh : G.playerHistory i.1 v.1 = h
    · simp only [hh, decide_true, Bool.true_and, ↓reduceIte, G.indHistoryTuple_eq_ite]
      have hm := rawMatchesEFCCE_eq_true_iff hG hraw I v.2
      by_cases hmn : G.matchesHistoryTuple (rawToPureProfile hG raw hraw)
          (G.efcceDevHistTuple I v.1)
      · simp only [hm.mpr hmn, ↓reduceIte, hmn, mul_one]
        rw [G.scaledLeafPayoff_cast_real hG v.2 i.1]; ring
      · have hmf : rawMatchesEFCCE G raw i.1 I.1 v.1 = false :=
          Bool.eq_false_iff.mpr fun ht => hmn (hm.mp ht)
        simp [hmf, hmn]
    · simp [hh]
  · simp [hleaf]

private theorem efcceRootXCoeff_cast_real {G : EFG} (hG : G.Valid) {raw : RawProfile}
    (hraw : rawProfileValid G raw = true) {i : Fin G.numPlayers} (I : G.InfoSet i) :
    (efcceRootXCoeff G i.1 I.1 raw : ℝ) =
      -((G.cpDenom : ℝ) *
        ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            G.indNode (rawToPureProfile hG raw hraw) v.1) := by
  classical
  unfold efcceRootXCoeff
  rw [Int.cast_neg, list_sum_map_range_cast_real, EFG.leaves_eq, Finset.sum_filter,
    Finset.sum_filter, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hleaf : G.isLeaf v.1 = true
  · simp only [hleaf, Bool.true_and, ↓reduceIte]
    rw [G.descendantOfInfoSetFast_eq hG.1 v.2]
    by_cases hd : G.descendantOfInfoSet i.1 I.1 v.1 = true
    · simp only [hd, Bool.true_and, ↓reduceIte, G.indNode_eq_ite]
      have hm := rawMatchesNode_eq_true_iff hG hraw v.2
      by_cases hmn : G.matchesNode (rawToPureProfile hG raw hraw) v.1
      · simp only [hm.mpr hmn, ↓reduceIte, hmn, mul_one]
        rw [G.scaledLeafPayoff_cast_real hG v.2 i.1]
      · have hmf : rawMatchesNode G raw v.1 = false :=
          Bool.eq_false_iff.mpr fun ht => hmn (hm.mp ht)
        simp [hmf, hmn]
    · simp [hd]
  · simp [hleaf]

theorem efcceRows_mem_LPFeasibility_iff {inst : EFGInstance} (hG : inst.game.Valid)
    {S : List RawProfile}
    (hS : ∀ r : Fin S.length, rawProfileValid inst.game S[r.1] = true) :
    efcceRows inst S ∈ LPFeasibility ↔
      inst.HasEFCCELPList (S.attach.map fun ⟨raw, hraw⟩ =>
        rawToPureProfile hG raw (by
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hraw
          exact hS ⟨k, hk⟩)) := by
  classical
  let G := inst.game
  let L := allISPair G
  have hL : L.Nodup := allISPair_nodup G
  let SP : List G.PureProfile := S.attach.map fun ⟨raw, hraw⟩ =>
    rawToPureProfile hG raw (by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hraw
      exact hS ⟨k, hk⟩)
  have hSPlen : SP.length = S.length := by simp [SP]
  have hDpos : (0 : ℝ) < (G.cpDenom : ℝ) := by exact_mod_cast G.cpDenom_pos
  have hbell_iff : ∀ (x : ℕ → ℝ) (i : Fin G.numPlayers) (I I' : G.InfoSet i) (a' : G.Actions i I'),
      linIneqSat x (efcceBellmanRow G S i.1 I.1 I'.1 a'.1) ↔
        (∑ v ∈ G.leaves.filter (fun v =>
            G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
            (∑ r : Fin S.length, x r.1 *
              G.indHistoryTuple (rawToPureProfile hG S[r.1] (hS r))
                (G.efcceDevHistTuple I v.1))) +
        (∑ J ∈ univ.filter (fun J : G.InfoSet i =>
            G.infoSetHistory J = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
          x (S.length + L.idxOf ((i.1, I.1), J.1)) / (G.cpDenom : ℝ)) ≤
        x (S.length + L.idxOf ((i.1, I.1), I'.1)) / (G.cpDenom : ℝ) := by
    intro x i I I' a'
    unfold efcceBellmanRow; simp only [linIneqSat_iff]
    rw [linIneqSat_sum_append, linIneqSat_sum_map_list, List.length_map, Int.cast_zero,
      G.infoSetHistoryFast_eq hG I']
    have hX : (∑ r : Fin S.length,
        (efcceBellmanXCoeff G i.1 I.1 (G.infoSetHistory I' ++ [(I'.1, a'.1)]) S[r.1] : ℝ) *
          x r.1) =
        (G.cpDenom : ℝ) *
          ∑ v ∈ G.leaves.filter (fun v =>
              G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
            (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
              (∑ r : Fin S.length, x r.1 *
                G.indHistoryTuple (rawToPureProfile hG S[r.1] (hS r))
                  (G.efcceDevHistTuple I v.1)) := by
      have h1 : ∀ r : Fin S.length,
          (efcceBellmanXCoeff G i.1 I.1 (G.infoSetHistory I' ++ [(I'.1, a'.1)]) S[r.1] : ℝ) *
            x r.1 =
          (G.cpDenom : ℝ) *
            ∑ v ∈ G.leaves.filter (fun v =>
                G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
              (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
                (x r.1 * G.indHistoryTuple (rawToPureProfile hG S[r.1] (hS r))
                  (G.efcceDevHistTuple I v.1)) := fun r => by
        rw [efcceBellmanXCoeff_cast_real hG (hS r), mul_assoc, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun v _ => by ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
    have hT := bellmanThetaBlock_sum hG hL
      (key := (i.1, I.1)) (fun J => (mem_allISPair_iff G i.1 I.1 J.1).mpr ⟨i.2, I.2, J.2⟩)
      (fun J hJ => ((mem_allISPair_iff G i.1 I.1 J).mp hJ).2.2)
      (G.infoSetHistory I' ++ [(I'.1, a'.1)]) I' S.length x
    have hdiv : ∀ s : Finset (G.InfoSet i),
        (∑ J ∈ s, x (S.length + L.idxOf ((i.1, I.1), J.1))) =
        (G.cpDenom : ℝ) * ∑ J ∈ s, x (S.length + L.idxOf ((i.1, I.1), J.1)) / (G.cpDenom : ℝ) := by
      intro s; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => by field_simp [ne_of_gt hDpos]
    have hdiv1 : x (S.length + L.idxOf ((i.1, I.1), I'.1)) =
        (G.cpDenom : ℝ) * (x (S.length + L.idxOf ((i.1, I.1), I'.1)) / (G.cpDenom : ℝ)) := by
      field_simp [ne_of_gt hDpos]
    rw [hdiv, hdiv1] at hT
    rw [hX, hT]
    dsimp only [G]
    constructor <;> intro h <;> nlinarith
  have hroot_iff : ∀ (x : ℕ → ℝ) (i : Fin G.numPlayers) (I : G.InfoSet i),
      linIneqSat x (efcceRootRow G S i.1 I.1) ↔
        x (S.length + L.idxOf ((i.1, I.1), I.1)) / (G.cpDenom : ℝ) ≤
          ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
            (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              (∑ r : Fin S.length, x r.1 * G.indNode (rawToPureProfile hG S[r.1] (hS r)) v.1) := by
    intro x i I
    unfold efcceRootRow; simp only [linIneqSat_iff]
    rw [linIneqSat_sum_append, linIneqSat_sum_map_list, linIneqSat_sum_map_list_shifted,
      List.length_map, Int.cast_zero]
    have hX : (∑ r : Fin S.length, (efcceRootXCoeff G i.1 I.1 S[r.1] : ℝ) * x r.1) =
        -((G.cpDenom : ℝ) *
          ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
            (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              (∑ r : Fin S.length, x r.1 *
                G.indNode (rawToPureProfile hG S[r.1] (hS r)) v.1)) := by
      have h1 : ∀ r : Fin S.length, (efcceRootXCoeff G i.1 I.1 S[r.1] : ℝ) * x r.1 =
          -((G.cpDenom : ℝ) *
            ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
              (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
                (x r.1 * G.indNode (rawToPureProfile hG S[r.1] (hS r)) v.1)) := fun r => by
        rw [efcceRootXCoeff_cast_real hG (hS r), neg_mul, mul_assoc, Finset.sum_mul]
        congr 2; refine Finset.sum_congr rfl fun v _ => by ring
      simp_rw [h1, Finset.sum_neg_distrib, ← Finset.mul_sum]
      congr 2; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
    have hT : (∑ k : Fin L.length,
        (((if decide (L[k.1] = ((i.1, I.1), I.1)) then (1 : ℤ) else 0) : ℤ) : ℝ) *
          x (S.length + k.1)) =
        (G.cpDenom : ℝ) * (x (S.length + L.idxOf ((i.1, I.1), I.1)) / (G.cpDenom : ℝ)) := by
      have heq : (∑ k : Fin L.length,
          (((if decide (L[k.1] = ((i.1, I.1), I.1)) then (1 : ℤ) else 0) : ℤ) : ℝ) *
            x (S.length + k.1)) =
          ∑ k : Fin L.length,
            (if L[k.1] = ((i.1, I.1), I.1) then (1 : ℝ) else 0) * x (S.length + k.1) := by
        refine Finset.sum_congr rfl fun k _ => by
          by_cases h : L[k.1] = ((i.1, I.1), I.1) <;> simp [h]
      rw [heq, sum_fin_list_eq_single L hL ((mem_allISPair_iff G i.1 I.1 I.1).mpr ⟨i.2, I.2, I.2⟩)
        (fun k => x (S.length + k))]
      field_simp [ne_of_gt hDpos]
    rw [hX, hT]
    constructor <;> intro h <;> nlinarith
  rw [mem_LPFeasibility_iff_exists_real]
  constructor
  · rintro ⟨x, hx⟩
    have hbase := (baseRows_sat_iff hG hS x).mp fun c hc => hx c (List.mem_append_left _ hc)
    let x' : Fin SP.length → ℝ := fun r => x r.1
    let θ : ∀ i : Fin G.numPlayers, G.InfoSet i → G.InfoSet i → ℝ :=
      fun i I J => x (S.length + L.idxOf ((i.1, I.1), J.1)) / (G.cpDenom : ℝ)
    refine ⟨x', θ, fun r => hbase.1 ⟨r.1, hSPlen ▸ r.2⟩, ?_, ?_,
      fun i I => ⟨fun I' hle a' => ?_, ?_⟩⟩
    · rw [← hbase.2.1]
      exact Finset.sum_equiv (finCongr hSPlen) (fun _ => by simp) fun _ _ => rfl
    · refine hbase.2.2.trans_eq ?_
      exact Finset.sum_equiv (finCongr hSPlen.symm) (fun _ => by simp) fun r _ => by
        simp only [finCongr_apply, Fin.val_cast, x', Fin.getElem_fin]
        rw [attach_map_rawToPureProfile_getElem hG hS r.1 r.2]
    · have hrow : efcceBellmanRow G S i.1 I.1 I'.1 a'.1 ∈ efcceRows inst S := by
        apply List.mem_append_right
        rw [List.mem_flatten]
        refine ⟨efcceRowsP G S i.1, List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩, ?_⟩
        unfold efcceRowsP
        rw [List.mem_flatten]
        refine ⟨efcceRowsI G S i.1 I.1,
          List.mem_map.mpr ⟨I.1, (G.mem_infoSetsDedup_iff i.1 I.1).mpr I.2, rfl⟩,
          List.mem_cons_of_mem _ ?_⟩
        rw [List.mem_flatten]
        have hleB : G.infoSetLeFast i.1 I.1 I'.1 = true :=
          (G.infoSetLeFast_eq_true_iff hG I I').mpr hle
        have ha'_lt : a'.1 < G.arityFast i.1 I'.1 := by
          rw [G.arityFast_eq_arity hG I'.2]; exact a'.2
        refine ⟨efcceRowsI' G S i.1 I.1 I'.1,
          List.mem_map.mpr ⟨I'.1, (G.mem_infoSetsDedup_iff i.1 I'.1).mpr I'.2, rfl⟩, ?_⟩
        simp only [efcceRowsI', hleB, ↓reduceIte]
        exact List.mem_map.mpr ⟨a'.1, List.mem_range.mpr ha'_lt, rfl⟩
      have hb := (hbell_iff x i I I' a').mp (hx _ hrow)
      refine (le_of_eq ?_).trans hb
      congr 1; refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
      exact Finset.sum_equiv (finCongr hSPlen) (fun _ => by simp) fun r _ => by
        simp only [finCongr_apply, Fin.val_cast, x', Fin.getElem_fin]
        rw [attach_map_rawToPureProfile_getElem hG hS r.1 (hSPlen ▸ r.2)]
        exact congrArg₂ (· * ·) rfl (congrArg (fun p => G.indHistoryTuple p _)
          (rawToPureProfile_congr hG _ _ (by simp)))
    · have hrow : efcceRootRow G S i.1 I.1 ∈ efcceRows inst S := by
        apply List.mem_append_right
        rw [List.mem_flatten]
        refine ⟨efcceRowsP G S i.1, List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩, ?_⟩
        unfold efcceRowsP
        rw [List.mem_flatten]
        exact ⟨efcceRowsI G S i.1 I.1,
          List.mem_map.mpr ⟨I.1, (G.mem_infoSetsDedup_iff i.1 I.1).mpr I.2, rfl⟩,
          List.mem_cons_self ..⟩
      have hr := (hroot_iff x i I).mp (hx _ hrow)
      refine hr.trans_eq ?_
      refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
      exact Finset.sum_equiv (finCongr hSPlen.symm) (fun _ => by simp) fun r _ => by
        simp only [finCongr_apply, Fin.val_cast, x', Fin.getElem_fin]
        rw [attach_map_rawToPureProfile_getElem hG hS r.1 r.2]
  · rintro ⟨x', θ, hx0, hx1, hobj, hdp⟩
    let x : ℕ → ℝ := fun j =>
      if h1 : j < S.length then x' ⟨j, hSPlen.symm ▸ h1⟩
      else if h2 : j - S.length < L.length then
        let q := L[j - S.length]
        if hq : q.1.1 < G.numPlayers ∧ q.1.2 ∈ G.infoSetsList q.1.1 ∧ q.2 ∈ G.infoSetsList q.1.1
        then (G.cpDenom : ℝ) * θ ⟨q.1.1, hq.1⟩ ⟨q.1.2, hq.2.1⟩ ⟨q.2, hq.2.2⟩
        else 0
      else 0
    have hx_theta : ∀ (i : Fin G.numPlayers) (I J : G.InfoSet i),
        x (S.length + L.idxOf ((i.1, I.1), J.1)) / (G.cpDenom : ℝ) = θ i I J := by
      intro i I J
      have hmem : ((i.1, I.1), J.1) ∈ L := (mem_allISPair_iff G i.1 I.1 J.1).mpr ⟨i.2, I.2, J.2⟩
      have hlt : L.idxOf ((i.1, I.1), J.1) < L.length := List.idxOf_lt_length_iff.mpr hmem
      have hnot : ¬ (S.length + L.idxOf ((i.1, I.1), J.1) < S.length) := by omega
      have hsub : S.length + L.idxOf ((i.1, I.1), J.1) - S.length = L.idxOf ((i.1, I.1), J.1) := by
        omega
      have hget : L[S.length + L.idxOf ((i.1, I.1), J.1) - S.length]'(by omega) =
          ((i.1, I.1), J.1) := by simp [hsub, List.getElem_idxOf hlt]
      have hval : ∀ q : (ℕ × ℕ) × ℕ, q = ((i.1, I.1), J.1) →
          (if hq : q.1.1 < G.numPlayers ∧ q.1.2 ∈ G.infoSetsList q.1.1 ∧
              q.2 ∈ G.infoSetsList q.1.1 then
            (G.cpDenom : ℝ) * θ ⟨q.1.1, hq.1⟩ ⟨q.1.2, hq.2.1⟩ ⟨q.2, hq.2.2⟩
          else 0) / (G.cpDenom : ℝ) = θ i I J := by
        rintro _ rfl
        simp only [i.2, I.2, J.2, and_self, ↓reduceDIte]
        field_simp [ne_of_gt hDpos]
        rfl
      dsimp only [x]
      rw [dite_eq_right hnot, dite_eq_left (by omega)]
      exact hval _ hget
    refine ⟨x, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hbase | hrest
    · refine (baseRows_sat_iff hG hS x).mpr ⟨fun r => ?_, ?_, ?_⟩ c hbase
      · simp only [x, r.2, ↓reduceDIte]; exact hx0 _
      · rw [← hx1]
        exact Finset.sum_equiv (finCongr hSPlen.symm) (fun _ => by simp) fun r _ => by
          simp only [x, r.2, ↓reduceDIte, finCongr_apply]
          exact congrArg x' (Fin.ext rfl)
      · refine hobj.trans_eq ?_
        exact Finset.sum_equiv (finCongr hSPlen) (fun _ => by simp) fun r _ => by
          have hr' : r.1 < S.length := hSPlen ▸ r.2
          simp only [finCongr_apply, Fin.val_cast, x, hr', ↓reduceDIte, Fin.getElem_fin]
          rw [attach_map_rawToPureProfile_getElem hG hS r.1 hr']
          exact congrArg₂ (· * ·) rfl (congrArg _ (rawToPureProfile_congr hG _ _ (by simp)))
    · rw [List.mem_flatten] at hrest
      obtain ⟨l1, hl1, hc1⟩ := hrest
      obtain ⟨iN, hiN, rfl⟩ := List.mem_map.mp hl1
      unfold efcceRowsP at hc1
      rw [List.mem_flatten] at hc1
      obtain ⟨l2, hl2, hc2⟩ := hc1
      obtain ⟨IN, hIN, rfl⟩ := List.mem_map.mp hl2
      let i : Fin G.numPlayers := ⟨iN, List.mem_range.mp hiN⟩
      let I : G.InfoSet i := ⟨IN, (G.mem_infoSetsDedup_iff iN IN).mp hIN⟩
      rcases List.mem_cons.mp hc2 with rfl | hbell
      · refine (hroot_iff x i I).mpr ?_
        rw [hx_theta]
        refine (hdp i I).2.trans_eq ?_
        refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
        exact Finset.sum_equiv (finCongr hSPlen) (fun _ => by simp) fun r _ => by
          have hr' : r.1 < S.length := hSPlen ▸ r.2
          simp only [finCongr_apply, Fin.val_cast, x, hr', ↓reduceDIte, Fin.getElem_fin]
          rw [attach_map_rawToPureProfile_getElem hG hS r.1 hr']
          exact congrArg₂ (· * ·) rfl (congrArg (fun p => G.indNode p v.1)
            (rawToPureProfile_congr hG _ _ (by simp)))
      · rw [List.mem_flatten] at hbell
        obtain ⟨l3, hl3, hc3⟩ := hbell
        obtain ⟨I'N, hI'N, rfl⟩ := List.mem_map.mp hl3
        let I' : G.InfoSet i := ⟨I'N, (G.mem_infoSetsDedup_iff iN I'N).mp hI'N⟩
        unfold efcceRowsI' at hc3
        split_ifs at hc3 with hleB
        · obtain ⟨a'N, ha'N, rfl⟩ := List.mem_map.mp hc3
          let a' : G.Actions i I' := ⟨a'N, by
            rw [← G.arityFast_eq_arity hG I'.2]; exact List.mem_range.mp ha'N⟩
          refine (hbell_iff x i I I' a').mpr ?_
          simp_rw [hx_theta]
          refine (le_of_eq ?_).trans ((hdp i I).1 I'
            ((G.infoSetLeFast_eq_true_iff hG I I').mp hleB) a')
          congr 1; refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
          exact Finset.sum_equiv (finCongr hSPlen.symm) (fun _ => by simp) fun r _ => by
            simp only [finCongr_apply, Fin.val_cast, x, r.2, ↓reduceDIte, Fin.getElem_fin]
            rw [attach_map_rawToPureProfile_getElem hG hS r.1 r.2]
            exact congrArg₂ (· * ·) (congrArg x' (Fin.ext rfl)) rfl
        · cases hc3

private theorem computableInPolyTime_efcceBellmanXCoeff :
    ComputableInPolyTime
      (fun p : (EFG × RawProfile) × ((ℕ × ℕ) × List (ℕ × ℕ)) =>
        efcceBellmanXCoeff p.1.1 p.2.1.1 p.2.1.2 p.2.2 p.1.2)
      (encPair (encPair encEFG encRawProfile)
        (encPair (encPair encUnary encNat) (encList (encPair encNat encUnary)))) encIntBin := by
  let encGR := encPair encEFG encRawProfile
  let encPI := encPair encUnary encNat
  let encH := encList (encPair encNat encUnary)
  let encPIH := encPair encPI encH
  let encIn := encPair encGR encPIH
  have hGR := fst encGR encPIH
  have hG := (fst encEFG encRawProfile).comp hGR
  have hPI := (fst encPI encH).comp (snd encGR encPIH)
  have hi := (fst encUnary encNat).comp hPI
  have hh := (snd encPI encH).comp (snd encGR encPIH)
  have hlen := (length encNodeSpec).comp (encEFG_nodes_polyTime hG)
  have hstep : ComputableInPolyTime
      (fun q : ((EFG × RawProfile) × ((ℕ × ℕ) × List (ℕ × ℕ))) × ℕ =>
        if q.1.1.1.isLeaf q.2 && decide (q.1.1.1.playerHistoryFast q.1.2.1.1 q.2 = q.1.2.2) &&
            rawMatchesEFCCE q.1.1.1 q.1.1.2 q.1.2.1.1 q.1.2.1.2 q.2 then
          q.1.1.1.scaledLeafPayoff q.2 q.1.2.1.1
        else 0)
      (encPair encIn encUnary) encIntBin := by
    have hq1 := fst encIn encUnary
    have hqv := snd encIn encUnary
    have hqG := hG.comp hq1
    have hqi := hi.comp hq1
    have hleaf := computableInPolyTime_isLeaf.comp (hqG.prod hqv)
    have hph := computableInPolyTime_playerHistoryFast.comp
      (hqG.prod ((unary_to_binary.comp hqi).prod hqv))
    have hheq := decide_eq' hph (hh.comp hq1)
    have hm := computableInPolyTime_rawMatchesEFCCE.comp
      ((hGR.comp hq1).prod ((hPI.comp hq1).prod hqv))
    have hpay := computableInPolyTime_scaledLeafPayoff.comp (hqG.prod (hqv.prod hqi))
    exact polyTime_of_eq
      (ComputableInPolyTime.ite (bool_and' (bool_and' hleaf hheq) hm) hpay (const (0 : ℤ)))
      fun _ => rfl
  exact polyTime_of_eq (intBin_sum.comp (mapWithInput (unary_range' hlen) hstep)) fun _ => rfl

private theorem computableInPolyTime_efcceRootXCoeff :
    ComputableInPolyTime
      (fun p : (EFG × RawProfile) × (ℕ × ℕ) => efcceRootXCoeff p.1.1 p.2.1 p.2.2 p.1.2)
      (encPair (encPair encEFG encRawProfile) (encPair encUnary encNat)) encIntBin := by
  let encGR := encPair encEFG encRawProfile
  let encPI := encPair encUnary encNat
  let encIn := encPair encGR encPI
  have hGR := fst encGR encPI
  have hG := (fst encEFG encRawProfile).comp hGR
  have hi := (fst encUnary encNat).comp (snd encGR encPI)
  have hI := (snd encUnary encNat).comp (snd encGR encPI)
  have hlen := (length encNodeSpec).comp (encEFG_nodes_polyTime hG)
  have hstep : ComputableInPolyTime
      (fun q : ((EFG × RawProfile) × (ℕ × ℕ)) × ℕ =>
        if q.1.1.1.isLeaf q.2 && q.1.1.1.descendantOfInfoSetFast q.1.2.1 q.1.2.2 q.2 &&
            rawMatchesNode q.1.1.1 q.1.1.2 q.2 then
          q.1.1.1.scaledLeafPayoff q.2 q.1.2.1
        else 0)
      (encPair encIn encUnary) encIntBin := by
    have hq1 := fst encIn encUnary
    have hqv := snd encIn encUnary
    have hqG := hG.comp hq1
    have hqi := hi.comp hq1
    have hleaf := computableInPolyTime_isLeaf.comp (hqG.prod hqv)
    have hdesc := computableInPolyTime_descendantOfInfoSetFast.comp
      (hqG.prod ((unary_to_binary.comp hqi).prod ((hI.comp hq1).prod hqv)))
    have hm := computableInPolyTime_rawMatchesNode.comp ((hGR.comp hq1).prod hqv)
    have hpay := computableInPolyTime_scaledLeafPayoff.comp (hqG.prod (hqv.prod hqi))
    exact polyTime_of_eq
      (ComputableInPolyTime.ite (bool_and' (bool_and' hleaf hdesc) hm) hpay (const (0 : ℤ)))
      fun _ => rfl
  exact polyTime_of_eq
    (intBin_neg.comp (intBin_sum.comp (mapWithInput (unary_range' hlen) hstep))) fun _ => rfl

private theorem computableInPolyTime_efcceBellmanRow :
    ComputableInPolyTime
      (fun p : (((EFG × List RawProfile) × (ℕ × ℕ)) × ℕ) × ℕ =>
        efcceBellmanRow p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encEFG (encList encRawProfile))
        (encPair encUnary encNat)) encNat) encUnary) encLinearInequality := by
  let encGS := encPair encEFG (encList encRawProfile)
  let encPI := encPair encUnary encNat
  let encA := encPair encGS encPI
  let encB := encPair encA encNat
  let encIn := encPair encB encUnary
  have hB := fst encB encUnary
  have hA := (fst encA encNat).comp hB
  have hGS := (fst encGS encPI).comp hA
  have hG := (fst encEFG (encList encRawProfile)).comp hGS
  have hS := (snd encEFG (encList encRawProfile)).comp hGS
  have hPI := (snd encGS encPI).comp hA
  have hi := (fst encUnary encNat).comp hPI
  have hI' := (snd encA encNat).comp hB
  have ha' := snd encB encUnary
  have hhist0 := computableInPolyTime_infoSetHistoryFast.comp (hG.prod (hi.prod hI'))
  have hpair := listCons_polyTime (hI'.prod ha') (const ([] : List (ℕ × ℕ)))
  have hh := listAppend_polyTime hhist0 hpair
  have hxstep : ComputableInPolyTime
      (fun r : ((((EFG × List RawProfile) × (ℕ × ℕ)) × ℕ) × ℕ) × RawProfile =>
        efcceBellmanXCoeff r.1.1.1.1.1 r.1.1.1.2.1 r.1.1.1.2.2
          (r.1.1.1.1.1.infoSetHistoryFast r.1.1.1.2.1 r.1.1.2 ++ [(r.1.1.2, r.1.2)]) r.2)
      (encPair encIn encRawProfile) encIntBin :=
    polyTime_of_eq (computableInPolyTime_efcceBellmanXCoeff.comp
      (((hG.comp (fst encIn encRawProfile)).prod (snd encIn encRawProfile)).prod
        ((hPI.comp (fst encIn encRawProfile)).prod (hh.comp (fst encIn encRawProfile)))))
      fun _ => rfl
  have hxBlock := mapWithInput (encIn := encIn)
    (f := fun p raw => efcceBellmanXCoeff p.1.1.1.1 p.1.1.2.1 p.1.1.2.2
      (p.1.1.1.1.infoSetHistoryFast p.1.1.2.1 p.1.2 ++ [(p.1.2, p.2)]) raw) hS hxstep
  have htBlock := (computableInPolyTime_bellmanThetaBlock (encA := encPI)).comp
    ((((hG.prod hi).prod (hh.prod (hPI.prod hI'))).prod (computableInPolyTime_allISPair.comp hG)))
  exact polyTime_of_eq
    (encLinearInequality_mk_polyTime (listAppend_polyTime hxBlock htBlock) (const (0 : ℤ)))
    fun _ => rfl

private theorem computableInPolyTime_efcceRootXBlock :
    ComputableInPolyTime
      (fun p : (EFG × List RawProfile) × (ℕ × ℕ) =>
        p.1.2.map fun raw => efcceRootXCoeff p.1.1 p.2.1 p.2.2 raw)
      (encPair (encPair encEFG (encList encRawProfile)) (encPair encUnary encNat))
      (encList encIntBin) := by
  let encGS := encPair encEFG (encList encRawProfile)
  let encPI := encPair encUnary encNat
  let encIn := encPair encGS encPI
  have hG := (fst encEFG (encList encRawProfile)).comp (fst encGS encPI)
  have hS := (snd encEFG (encList encRawProfile)).comp (fst encGS encPI)
  have hPI := snd encGS encPI
  have hxstep : ComputableInPolyTime
      (fun r : ((EFG × List RawProfile) × (ℕ × ℕ)) × RawProfile =>
        efcceRootXCoeff r.1.1.1 r.1.2.1 r.1.2.2 r.2)
      (encPair encIn encRawProfile) encIntBin :=
    polyTime_of_eq (computableInPolyTime_efcceRootXCoeff.comp
      (((hG.comp (fst encIn encRawProfile)).prod (snd encIn encRawProfile)).prod
        (hPI.comp (fst encIn encRawProfile)))) fun _ => rfl
  exact polyTime_of_eq (mapWithInput hS hxstep) fun _ => rfl

private theorem computableInPolyTime_efcceRootThetaBlock :
    ComputableInPolyTime
      (fun p : (EFG × List RawProfile) × (ℕ × ℕ) =>
        (allISPair p.1.1).map fun q => if decide (q = (p.2, p.2.2)) then (1 : ℤ) else 0)
      (encPair (encPair encEFG (encList encRawProfile)) (encPair encUnary encNat))
      (encList encIntBin) := by
  let encGS := encPair encEFG (encList encRawProfile)
  let encPI := encPair encUnary encNat
  let encIn := encPair encGS encPI
  let encQ := encPair encPI encNat
  have hG := (fst encEFG (encList encRawProfile)).comp (fst encGS encPI)
  have hPI := snd encGS encPI
  have hi := (fst encUnary encNat).comp hPI
  have hI := (snd encUnary encNat).comp hPI
  have htstep : ComputableInPolyTime
      (fun r : ((EFG × List RawProfile) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) =>
        if decide (r.2 = (r.1.2, r.1.2.2)) then (1 : ℤ) else 0)
      (encPair encIn encQ) encIntBin := by
    have hr1 := fst encIn encQ
    have hrq := snd encIn encQ
    have hq1 := (fst encUnary encNat).comp ((fst encPI encNat).comp hrq)
    have hq2 := (snd encUnary encNat).comp ((fst encPI encNat).comp hrq)
    have hq3 := (snd encPI encNat).comp hrq
    have hc := bool_and' (bool_and' (decide_eq' hq1 (hi.comp hr1)) (decide_eq' hq2 (hI.comp hr1)))
      (decide_eq' hq3 (hI.comp hr1))
    refine polyTime_of_eq (ComputableInPolyTime.ite hc (const (1 : ℤ)) (const (0 : ℤ))) ?_
    intro ⟨⟨_, ⟨i, I⟩⟩, ⟨⟨i', I'⟩, J⟩⟩
    by_cases h1 : i' = i <;> by_cases h2 : I' = I <;> by_cases h3 : J = I <;>
      simp [h1, h2, h3]
  exact polyTime_of_eq (mapWithInput (computableInPolyTime_allISPair.comp hG) htstep) fun _ => rfl

private theorem computableInPolyTime_efcceRootRow :
    ComputableInPolyTime
      (fun p : (EFG × List RawProfile) × (ℕ × ℕ) => efcceRootRow p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encEFG (encList encRawProfile)) (encPair encUnary encNat))
      encLinearInequality :=
  polyTime_of_eq
    (encLinearInequality_mk_polyTime
      (listAppend_polyTime computableInPolyTime_efcceRootXBlock
        computableInPolyTime_efcceRootThetaBlock)
      (const (0 : ℤ)))
    fun _ => rfl

private theorem computableInPolyTime_efcceRowsI'List :
    ComputableInPolyTime
      (fun p : ((EFG × List RawProfile) × (ℕ × ℕ)) × ℕ =>
        (List.range (p.1.1.1.arityFast p.1.2.1 p.2)).map fun a' =>
          efcceBellmanRow p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2 a')
      (encPair (encPair (encPair encEFG (encList encRawProfile)) (encPair encUnary encNat)) encNat)
      (encList encLinearInequality) := by
  let encGS := encPair encEFG (encList encRawProfile)
  let encPI := encPair encUnary encNat
  let encA := encPair encGS encPI
  have hG := (fst encEFG (encList encRawProfile)).comp ((fst encGS encPI).comp (fst encA encNat))
  have hi := (fst encUnary encNat).comp ((snd encGS encPI).comp (fst encA encNat))
  have hI' := snd encA encNat
  have har := computableInPolyTime_arityFast.comp (hG.prod ((unary_to_binary.comp hi).prod hI'))
  exact polyTime_of_eq
    (mapWithInput (unary_range' har) computableInPolyTime_efcceBellmanRow) fun _ => rfl

private theorem computableInPolyTime_efcceRowsI' :
    ComputableInPolyTime
      (fun p : ((EFG × List RawProfile) × (ℕ × ℕ)) × ℕ =>
        efcceRowsI' p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encEFG (encList encRawProfile)) (encPair encUnary encNat)) encNat)
      (encList encLinearInequality) := by
  let encGS := encPair encEFG (encList encRawProfile)
  let encPI := encPair encUnary encNat
  let encA := encPair encGS encPI
  have hG := (fst encEFG (encList encRawProfile)).comp ((fst encGS encPI).comp (fst encA encNat))
  have hPI := (snd encGS encPI).comp (fst encA encNat)
  have hi := (fst encUnary encNat).comp hPI
  have hI := (snd encUnary encNat).comp hPI
  have hI' := snd encA encNat
  have hle := computableInPolyTime_infoSetLeFast.comp (hG.prod (hi.prod (hI.prod hI')))
  exact polyTime_of_eq
    (ComputableInPolyTime.ite hle computableInPolyTime_efcceRowsI'List
      (const ([] : List LinearInequality))) fun _ => rfl

private theorem computableInPolyTime_efcceRowsIBell :
    ComputableInPolyTime
      (fun p : (EFG × List RawProfile) × (ℕ × ℕ) =>
        ((p.1.1.infoSetsDedup p.2.1).map fun I' => efcceRowsI' p.1.1 p.1.2 p.2.1 p.2.2 I').flatten)
      (encPair (encPair encEFG (encList encRawProfile)) (encPair encUnary encNat))
      (encList encLinearInequality) := by
  have hG := (fst encEFG (encList encRawProfile)).comp
    (fst (encPair encEFG (encList encRawProfile)) (encPair encUnary encNat))
  have hi := (fst encUnary encNat).comp
    (snd (encPair encEFG (encList encRawProfile)) (encPair encUnary encNat))
  have hIS := computableInPolyTime_infoSetsDedup.comp (hG.prod (unary_to_binary.comp hi))
  exact polyTime_of_eq (flatMap_map_polyTime hIS computableInPolyTime_efcceRowsI') fun _ => rfl

private theorem computableInPolyTime_efcceRowsI :
    ComputableInPolyTime
      (fun p : (EFG × List RawProfile) × (ℕ × ℕ) => efcceRowsI p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encEFG (encList encRawProfile)) (encPair encUnary encNat))
      (encList encLinearInequality) :=
  polyTime_of_eq
    (listCons_polyTime computableInPolyTime_efcceRootRow computableInPolyTime_efcceRowsIBell)
    fun _ => rfl

private theorem computableInPolyTime_efcceRowsP :
    ComputableInPolyTime
      (fun p : (EFG × List RawProfile) × ℕ => efcceRowsP p.1.1 p.1.2 p.2)
      (encPair (encPair encEFG (encList encRawProfile)) encUnary)
      (encList encLinearInequality) := by
  let encGS := encPair encEFG (encList encRawProfile)
  let encIn := encPair encGS encUnary
  have hGS := fst encGS encUnary
  have hG := (fst encEFG (encList encRawProfile)).comp hGS
  have hi := snd encGS encUnary
  have hIS := computableInPolyTime_infoSetsDedup.comp (hG.prod (unary_to_binary.comp hi))
  have hstep : ComputableInPolyTime
      (fun q : ((EFG × List RawProfile) × ℕ) × ℕ => efcceRowsI q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair encIn encNat) (encList encLinearInequality) :=
    polyTime_of_eq (computableInPolyTime_efcceRowsI.comp
      ((hGS.comp (fst encIn encNat)).prod
        ((hi.comp (fst encIn encNat)).prod (snd encIn encNat)))) fun _ => rfl
  exact polyTime_of_eq (flatMap_map_polyTime hIS hstep) fun _ => rfl

private def efcceDevRows (G : EFG) (S : List RawProfile) : List LinearInequality :=
  ((List.range G.numPlayers).map fun i => efcceRowsP G S i).flatten

private theorem computableInPolyTime_efcceDevRows :
    ComputableInPolyTime (fun p : EFG × List RawProfile => efcceDevRows p.1 p.2)
      (encPair encEFG (encList encRawProfile)) (encList encLinearInequality) := by
  have hG := fst encEFG (encList encRawProfile)
  have hnp := encEFG_numPlayers_polyTime hG
  exact polyTime_of_eq (flatMap_map_polyTime (unary_range' hnp) computableInPolyTime_efcceRowsP)
    fun _ => rfl

theorem computableInPolyTime_efcceRows :
    ComputableInPolyTime (fun p : EFGInstance × List RawProfile => efcceRows p.1 p.2)
      (encPair encEFGInstance (encList encRawProfile)) LPFeasibility.encSystem := by
  have hI := fst encEFGInstance (encList encRawProfile)
  have hS := snd encEFGInstance (encList encRawProfile)
  have hdev : ComputableInPolyTime
      (fun p : EFGInstance × List RawProfile => efcceDevRows p.1.game p.2)
      (encPair encEFGInstance (encList encRawProfile)) (encList encLinearInequality) :=
    polyTime_of_eq
      (computableInPolyTime_efcceDevRows.comp ((encEFGInstance_game_polyTime hI).prod hS))
      fun _ => rfl
  exact polyTime_of_eq (listAppend_polyTime computableInPolyTime_baseRows hdev) fun _ => rfl

/-- **`NP` membership of `EFCCEThreshold`**. -/
theorem EFCCEThreshold_mem_NP : EFCCEThreshold ∈ NP encEFGInstance := by
  refine mem_NP_of_polyTime_LP (Decoder.list decoder_rawProfile)
    computableInPolyTime_rawSupportGuard computableInPolyTime_efcceRows
    supportWitnessPoly ?_ ?_
  · intro inst S hguard hlp
    simp only [rawSupportGuard_eq, Bool.and_eq_true, EFGInstance.validBool_eq_true_iff,
      decide_eq_true_eq, List.all_eq_true] at hguard
    have hS : ∀ r : Fin S.length, rawProfileValid inst.game S[r.1] = true := fun r =>
      hguard.2 S[r.1] (List.getElem_mem r.2)
    have hlist := (efcceRows_mem_LPFeasibility_iff hguard.1.1.1 hS).mp hlp
    exact ⟨hguard.1.1, (inst.hasEFCCELPList_iff hguard.1.1.1).mpr
      ⟨_, by simpa using hguard.1.2, hlist⟩⟩
  · rintro inst ⟨hV, hmu⟩
    obtain ⟨S, hSlen, hlist⟩ := (inst.hasEFCCELPList_iff hV.1).mp hmu
    let Sraw := S.map (pureProfileToRaw inst.game)
    have hSvalid : ∀ r : Fin Sraw.length, rawProfileValid inst.game Sraw[r.1] = true := fun r => by
      have hr : r.1 < S.length := by simpa [Sraw] using r.2
      simpa [Sraw, List.getElem_map] using rawProfileValid_pureProfileToRaw hV.1 S[r.1]
    refine ⟨Sraw, ?_, ?_, ?_⟩
    · simp only [rawSupportGuard_eq, Bool.and_eq_true, EFGInstance.validBool_eq_true_iff,
        decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨hV, by simpa [Sraw] using hSlen⟩, fun raw hraw => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hraw
      exact hSvalid ⟨k, hk⟩
    · rw [efcceRows_mem_LPFeasibility_iff hV.1 hSvalid,
        attach_map_pureProfileToRaw_eq hV.1 S hSvalid]
      exact hlist
    · have hN : inst.game.nodes.length ≤ (encEFGInstance inst).length :=
        (nodes_length_le_length_encEFG inst.game).trans (encEFGInstance_game_length_le inst)
      exact length_encList_pureProfileToRaw_le_poly hV.1 S hSlen
        (Nat.add_le_add_right (Nat.mul_le_mul hN (Nat.add_le_add_right hN 1)) 1)

/-- **Theorem 2 (`theo:Correlated-NPCom`, EFCCE)**: `EFCCEThreshold` is `NP`-complete. -/
theorem EFCCEThreshold_npComplete : NPComplete encEFGInstance EFCCEThreshold :=
  ⟨EFCCEThreshold_mem_NP, EFCCEThreshold_npHard⟩


end Papers.arxiv_2507_11509
