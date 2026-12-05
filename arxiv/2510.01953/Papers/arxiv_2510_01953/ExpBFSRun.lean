module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, Niklas Galke, Konstantinos
   Meichanetzidis, "Formal Framework for Quantum Advantage", arXiv:2510.01953,
   https://arxiv.org/abs/2510.01953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01953.ExpBFS

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Output
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameterized Quantum BFS Correctness (`expBfs_accept`, `expBfs_reject`)

This module proves completeness and soundness (`expBfs_accept` and `expBfs_reject`) of the
parameterized quantum BFS simulator constructed in `ExpBFS.lean`.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM GateCode Finset

section ExpBFSRun

/-! ### Section 4: Parameterized BFS Correctness (`expBfsMain_accept`, `expBfsMain_reject`) -/

private lemma eFinEval_prob (δ₀ : ℝ) (a : ExpParam) (x : List Bool) (hx : x.length = a.1.1)
    (Z : Fin (expBfsWidth δ₀ a.1.1 a.1.2 a.2) → Bool)
    (hZx : ∀ i < a.1.1, readBit Z i = x.getD i false)
    (hZ_ge : ∀ q, eFinOff δ₀ a ≤ q → readBit Z q = false) :
    classicalRun (eFinStage δ₀ a) Z ∈ accepting (expBfsWidth δ₀ a.1.1 a.1.2 a.2) ↔
      expFinFn a.1.1 a.1.2 (x ++ List.ofFn fun i : Fin (eStateLen a.1.1 a.1.2) =>
        readBit Z (eInOff δ₀ a a.1.1 + i.1)) = [true] := by
  rcases a with ⟨⟨n, S⟩, K⟩
  let a : ExpParam := ((n, S), K); let N := expBfsWidth δ₀ n S K
  let finIn := x ++ List.ofFn fun i : Fin (eStateLen n S) => readBit Z (eInOff δ₀ a n + i.1)
  have hfinIn_len : finIn.length = n + eStateLen n S := by simp [finIn, hx]
  let g1 := copyRangeCodes 0 (eFinOff δ₀ a) n
  let g2 := copyRangeCodes (eInOff δ₀ a n) (eFinOff δ₀ a + n) (eStateLen n S)
  let g3 := (Reversible.codes (n + eStateLen n S) (eZFin a)
    (mkExpBFSCircs.finCirc a).code.1).map (shift (eFinOff δ₀ a))
  let outW := eFinOff δ₀ a +
    Reversible.outQubit (eZFin a) ((mkExpBFSCircs.finCirc a).code.2.getD 0 0)
  let g4 : List GateCode := [(false, eResBit δ₀ a, [outW])]
  let Z1 := classicalRun g1 Z; let Z2 := classicalRun g2 Z1; let Z3 := classicalRun g3 Z2
  let Z4 := classicalRun g4 Z3; let Z5 := classicalRun (swapCodes (eResBit δ₀ a)) Z4
  have hinOff_ge : n ≤ eInOff δ₀ ((n, S), K) n := by simp [eInOff_eq]
  have h1_r := readBit_classicalRun_copyRangeCodes (N := N) (src := 0) (dst := eFinOff δ₀ a)
    (len := n) (Or.inl (by simp [a, eFinOff_eq, eInOff_eq]; omega))
    (by simp [N, expBfsWidth_eq, eResBit_eq, eFinOff_eq]; omega)
    (by simp [a, N, expBfsWidth_eq, eResBit_eq, eZFin_eq]; omega) Z
    (fun i hi => hZ_ge _ (by simp [a, eFinOff_eq]))
  have h2_r := readBit_classicalRun_copyRangeCodes (N := N) (src := eInOff δ₀ a n)
    (dst := eFinOff δ₀ a + n) (len := eStateLen n S)
    (Or.inl (by simp [a, eFinOff_eq, eInOff_eq]))
    (by simp [a, N, expBfsWidth_eq, eResBit_eq, eFinOff_eq]; omega)
    (by simp [a, N, expBfsWidth_eq, eResBit_eq, eZFin_eq]; omega) Z1 (fun i hi => by
      dsimp only [Z1]; rw [h1_r.2 _ (fun j hj => by simp [a, eFinOff_eq] at *; omega)]
      exact hZ_ge _ (by simp [a, eFinOff_eq] at *; omega))
  have hZ2_in : ∀ i < n + eStateLen n S,
      readBit Z2 (eFinOff δ₀ a + i) = finIn.getD i false := by
    intro i hi; by_cases hin : i < n
    · dsimp only [Z2, Z1]
      rw [h2_r.2 (eFinOff δ₀ a + i) (fun j hj => by omega), h1_r.1 i hin, zero_add, hZx i hin,
        List.getD_append _ _ _ _ (by simp [hx, hin])]
    · have his : i - n < eStateLen n S := by omega
      dsimp only [Z2, Z1]
      rw [show eFinOff δ₀ a + i = eFinOff δ₀ a + n + (i - n) by omega, h2_r.1 (i - n) his,
        h1_r.2 (eInOff δ₀ a n + (i - n)) (fun j hj => by simp [a, eFinOff_eq] at *; omega),
        List.getD_append_right _ _ _ _ (by simp [a] at *; omega), hx]
      change readBit Z (eInOff δ₀ a n + (i - n)) = (List.ofFn fun i : Fin (eStateLen n S) =>
        readBit Z (eInOff δ₀ a n + i.1)).getD (i - n) false
      rw [List.getD_eq_getElem _ _ (by simp [his])]; simp
  have hZ2_ge : ∀ q, eFinOff δ₀ a + (n + eStateLen n S) ≤ q → readBit Z2 q = false :=
    fun q hq => by
      dsimp only [Z2, Z1]
      rw [h2_r.2 q (by simp [a] at *; omega), h1_r.2 q (by simp [a] at *; omega)]
      exact hZ_ge q (by simp [a, eFinOff_eq] at *; omega)
  have h3_r := readBit_classicalRun_revShiftCodes (o := eFinOff δ₀ a)
    (inW := n + eStateLen n S) (z := eZFin a) (N := N)
    (gates := (mkExpBFSCircs.finCirc a).code.1) le_rfl
    (by simp [a, N, expBfsWidth_eq, eResBit_eq, eZFin_eq])
    hfinIn_len hZ2_in (fun q hq _ => hZ2_ge (eFinOff δ₀ a + q) (by omega))
  have hZ3_out : readBit Z3 outW = (expFinFn n S finIn).getD 0 false := by
    dsimp only [Z3, g3, outW, Reversible.outQubit]
    rw [h3_r.1 _ (Nat.lt_succ_of_le (Nat.min_le_left _ _))]
    have hev := mkExpBFSCircs.hfinEval a (fun i => finIn[i.1]'(by dsimp [a] at *; omega)) 0
    have hout : (mkExpBFSCircs.finCirc a).code.2.getD 0 0 =
        ((mkExpBFSCircs.finCirc a).outputs 0).toNat := by
      simp [Circuits.Circuit.code, List.getD_eq_getElem?_getD]
    have houtz : ((mkExpBFSCircs.finCirc a).outputs 0).toNat ≤ eZFin a := by
      rw [show eZFin a = n + eStateLen n S + (mkExpBFSCircs.finCirc a).code.1.length from rfl,
        Circuits.Circuit.length_code_fst]
      exact ((mkExpBFSCircs.finCirc a).outputs 0).toNat_lt.le
    rw [hout, min_eq_right houtz]
    have hlist : List.ofFn (fun i : Fin (n + eStateLen n S) =>
        finIn[i.1]'(by dsimp [a] at *; omega)) = finIn :=
      List.ext_getElem (by simp [hfinIn_len]) (fun _ _ _ => by simp)
    rw [Circuits.Circuit.eval_eq_getD _ _ false, hlist] at hev; exact hev
  have hZ3_res : readBit Z3 (eResBit δ₀ a) = false := by
    dsimp only [Z3, g3]
    rw [h3_r.2 (eResBit δ₀ a) (Or.inr (by simp [a, eResBit_eq, eZFin_eq])),
      hZ2_ge _ (by simp [a, eResBit_eq, eZFin_eq]; omega)]
  have hZ4_res : readBit Z4 (eResBit δ₀ a) = (expFinFn n S finIn).getD 0 false := by
    have hlt_r : eResBit δ₀ a < N := by simp [a, N, expBfsWidth_eq]
    have hnr : ∀ g ∈ g4, ∀ g' ∈ g4, GateCode.target g ∉ GateCode.controls g' := by
      intro g hg g' hg'; simp only [g4, List.mem_singleton] at hg hg'; subst hg; subst hg'
      have hoq : Reversible.outQubit (eZFin a) ((mkExpBFSCircs.finCirc a).code.2.getD 0 0) ≤
          eZFin a := Nat.min_le_left _ _
      simp only [GateCode.target, GateCode.controls, List.mem_singleton, outW, eResBit_eq]; omega
    have hm := readBit_classicalRun_of_mem (m := N) (fun g hg => by
      simp only [g4, List.mem_singleton] at hg; subst hg; exact hlt_r) (by simp [g4]) hnr Z3
      (List.mem_singleton.mpr rfl)
    simp only [g4, GateCode.target, GateCode.controls, List.all_cons, List.all_nil, Bool.and_true,
      hZ3_res, hZ3_out, Bool.false_xor] at hm
    exact hm
  have hZ5_0 : readBit Z5 0 = (expFinFn n S finIn).getD 0 false := by
    dsimp only [Z5]
    rw [readBit_classicalRun_swapCodes
        (by simp only [a, eResBit_eq, eFinOff_eq, eInOff_eq]; omega)
        (by simp only [a, expBfsWidth_eq, eResBit_eq]; omega),
      readBit_of_lt _ (by simp only [a, expBfsWidth_eq, eResBit_eq]; omega),
      show Z4 ⟨eResBit δ₀ a, _⟩ = readBit Z4 (eResBit δ₀ a) from (readBit_fin Z4 _).symm, hZ4_res]
  rw [show classicalRun (eFinStage δ₀ a) Z = Z5 by
      simp only [eFinStage_eq, classicalRun_append, Z1, Z2, Z3, Z4, Z5, g1, g2, g3, g4, outW]; rfl,
    mem_accepting (by simp only [expBfsWidth_eq]; omega),
    ← readBit_fin Z5 ⟨0, by simp only [expBfsWidth_eq]; omega⟩]
  change readBit Z5 0 = true ↔ expFinFn n S finIn = [true]
  rw [hZ5_0]; rw [expFinFn_eq]; dsimp only
  generalize (decide (encCNF (cnfDecoder.decode (finIn.take n)) = finIn.take n) &&
    (List.range (expS S)).any fun p => evalDistinctVars (cnfDecoder.decode (finIn.take n))
      (((finIn.drop n).drop (p * n)).take n |>.take
        (cnfDecoder.decode (finIn.take n)).distinctVars.length)) = b
  cases b <;> simp

private lemma eParseSim_eq {K : ℕ} {P y : List Bool} {n : ℕ} {U' : QuantumCircuitDesc}
    (_hy_len : y.length =
      satPadLen n) (hgen : GeneratesCircuitWithinFor P y K U' (max 2 (satPadLen n))) :
    U'.WellFormed (max 2 (satPadLen n)) ∧ U'.1 ≤ eW n K ∧ U'.2.length ≤ K ∧
      parseSimCircuit P y K (max 2 (satPadLen n)) (eW n K) K = U' := by
  have ⟨_, hout', hdec', hwf'⟩ := hgen
  have hUW' : U'.1 ≤ eW n K := (le_length_of_decodeQuantumCircuit? hdec').1.trans
    ((length_mem_condUniversalTMRunFor_le hout').trans
      (le_trans (Nat.le_add_left _ _) (le_max_right 2 _)))
  have hUK' : U'.2.length ≤ K :=
    (le_length_of_decodeQuantumCircuit? hdec').2.trans (length_mem_condUniversalTMRunFor_le hout')
  exact ⟨hwf', hUW', hUK', parseSimCircuit_eq_of_generates hgen hUW' hUK'⟩

private def eInv (δ₀ : ℝ) (a : ExpParam) (φ : CNF ℕ) (b_max : List Bool) (k' : ℕ)
    (Z : Fin (expBfsWidth δ₀ a.1.1 a.1.2 a.2) → Bool) : Prop :=
  (∀ i < a.1.1, readBit Z i = (encCNF φ).getD i false) ∧
  (∀ q, eRBase δ₀ a k' ≤ q → readBit Z q = false) ∧
  ∃ p < expS a.1.2,
    (List.ofFn fun i : Fin a.1.1 => readBit Z (eInOff δ₀ a k' + p * a.1.1 + i.1)).take
      (min k' φ.distinctVars.length) = b_max.take (min k' φ.distinctVars.length)

private lemma eQ_idx_lt {S p j : ℕ} (hp : p < expS S) (hj : j < 2 * expS S) :
    p * (2 * expS S) + j < eQ S := by
  have h := Nat.mul_le_mul_right (2 * expS S) hp; rw [Nat.succ_mul] at h; rw [eQ_eq]; omega

private lemma getElem_flatMap_u {α β γ : Type*} (cands : List β) (k : ℕ) (hc : cands.length = k)
    (f : α → β → γ) (ps : List α) {p0 : ℕ} (hp0 : p0 < ps.length) {j0 : ℕ} (hj0 : j0 < k) :
    (ps.flatMap fun P => cands.map fun cand => f P cand)[p0 * k + j0]'(by
      simp only [List.length_flatMap, List.length_map, hc, List.map_const',
        List.sum_replicate, smul_eq_mul]; nlinarith) =
          f (ps[p0]'hp0) (cands[j0]'(hc.symm ▸ hj0)) := by
  induction ps generalizing p0 with
  | nil => cases hp0
  | cons P0 ps ih =>
    cases p0 with
    | zero => simp [List.getElem_append_left, hj0, hc]
    | succ p0 =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hge : cands.length ≤ (p0 + 1) * k + j0 := by rw [hc, Nat.succ_mul]; omega
      rw [List.getElem_append_right (by simpa [List.length_map] using hge)]
      simpa only [show (p0 + 1) * k + j0 - (cands.map fun cand => f P0 cand).length =
        p0 * k + j0 by rw [List.length_map, hc, Nat.succ_mul]; omega] using
          ih (Nat.succ_lt_succ_iff.mp hp0)

private lemma eStep_succ_post (δ₀ : ℝ) (a : ExpParam) (φ : CNF ℕ) {k : ℕ} (hk_lt : k < a.1.1)
    (b_max : List Bool) (hb_len : b_max.length = φ.distinctVars.length)
    (hmax : ∀ k' ≤ b_max.length, ∀ b' : List Bool, b'.length = k' →
      lexLt (b_max.take k') b' = true → ¬ (assignPrefix φ b').Satisfiable)
    (hk_dv : k < φ.distinctVars.length)
    (Z : Fin (expBfsWidth δ₀ a.1.1 a.1.2 a.2) → Bool)
    (hZx : ∀ i < a.1.1, readBit Z i = (encCNF φ).getD i false)
    {hp_prev : ℕ} (hp_lt : hp_prev < expS a.1.2)
    (hslot_prev : (List.ofFn fun i : Fin a.1.1 =>
      readBit Z (eInOff δ₀ a k + hp_prev * a.1.1 + i.1)).take (min k φ.distinctVars.length) =
        b_max.take (min k φ.distinctVars.length))
    (inBits : List Bool) (hinBits_eq : inBits = (List.ofFn fun i : Fin a.1.1 => readBit Z i.1) ++
      bitSelector a.1.1 k ++ (List.ofFn fun i : Fin (eStateLen a.1.1 a.1.2) =>
        readBit Z (eInOff δ₀ a k + i.1)))
    (hinBits_take : inBits.take a.1.1 = encCNF φ)
    (hdrop_k : (inBits.drop a.1.1).take a.1.1 = bitSelector a.1.1 k)
    (stateBits : List Bool) (hstateBits_drop : stateBits = inBits.drop (2 * a.1.1))
    (hstateBits_eq : stateBits =
      List.ofFn fun i : Fin (eStateLen a.1.1 a.1.2) => readBit Z (eInOff δ₀ a k + i.1))
    (hstateBits_len : stateBits.length = eStateLen a.1.1 a.1.2)
    (cands : List (List Bool)) (hcands_eq : cands = bfsCandidates a.1.1 k (expS a.1.2) stateBits)
    (p_star : ℕ) (hp_star_lt : p_star < expS a.1.2)
    (hsat_y : encCNF (padCNFTo (assignPrefix φ (b_max.take (k + 1))) (satPadLen a.1.1)) ∈
      encCNF '' SAT)
    (M_conf : Finset (Fin (eQ a.1.2))) (goodConf : Fin (eQ a.1.2) → Bool)
    (hq_conf : ∀ j : Fin (2 * expS a.1.2), (⟨p_star * (2 * expS a.1.2) + j.1,
      eQ_idx_lt hp_star_lt j.2⟩ : Fin (eQ a.1.2)) ∈ M_conf)
    (hq_mod : ∀ (q : Fin (eQ a.1.2)) (j : Fin (2 * expS a.1.2)),
      q.1 = p_star * (2 * expS a.1.2) + j.1 → q.1 % (2 * expS a.1.2) = j.1)
    (hqGood_prob : ∀ j : Fin (2 * expS a.1.2),
      (bfsCandidates a.1.1 k (expS a.1.2) stateBits)[j.1]'(by
          rw [length_bfsCandidates]; exact j.2) =
        b_max.take (k + 1) →
      goodConf ⟨p_star * (2 * expS a.1.2) + j.1, eQ_idx_lt hp_star_lt j.2⟩ = true)
    (cBits aBits : Fin (eQ a.1.2) → Bool) (hc_good : ∀ q ∈ M_conf, cBits q = goodConf q)
    (ha_good : ∀ q ∈ M_conf.filter (fun q => goodConf q = true),
      aBits q = @decide (encCNF (padCNFTo (assignPrefix φ
        (cands.getD (q.1 % (2 * expS a.1.2)) [])) (satPadLen a.1.1)) ∈ encCNF '' SAT)
        (Classical.propDecidable _))
    (Z' : Fin (expBfsWidth δ₀ a.1.1 a.1.2 a.2) → Bool)
    (hZ'_lt : ∀ i < eRBase δ₀ a k, readBit Z' i = readBit Z i)
    (hZ'_out : ∀ i < eStateLen a.1.1 a.1.2, readBit Z' (eOutOff δ₀ a k + i) =
      (expSelFn a.1.1 a.1.2 (inBits ++ List.ofFn cBits ++ List.ofFn aBits)).getD i false)
    (hZ'_ge : ∀ q, eOutOff δ₀ a k + eStateLen a.1.1 a.1.2 ≤ q → readBit Z' q = false) :
    eInv δ₀ a φ b_max (k + 1) Z' := by
  subst hcands_eq; let n := a.1.1; let S := a.1.2; let Se := expS S
  have hcands_len : (bfsCandidates n k Se stateBits).length = 2 * Se :=
    length_bfsCandidates n k Se stateBits
  refine ⟨fun i hi => by rw [hZ'_lt i (by simp only [eRBase_eq, eInOff_eq]; omega), hZx i hi],
    fun q hq => hZ'_ge q (by rw [eOutOff_eq]; exact hq), p_star, hp_star_lt, ?_⟩
  let b_next := b_max.take (k + 1)
  have hb_next_len : b_next.length = k + 1 := by simp [b_next, hb_len, hk_dv]
  let bk := b_max[k]'(hb_len.symm ▸ hk_dv)
  let j_good : ℕ := 2 * hp_prev + (if bk then 1 else 0)
  have hj_good_lt : j_good < 2 * Se := by
    have : (if bk then 1 else 0) ≤ 1 := by split_ifs <;> omega
    dsimp only [j_good, Se, S]; omega
  have hpref_prev : slotPref n k stateBits hp_prev = b_max.take k := by
    rw [min_eq_left hk_dv.le] at hslot_prev
    have hsub : (List.ofFn fun i : Fin n => readBit Z (eInOff δ₀ a k + hp_prev * n + i.1)).take k =
        slotPref n k stateBits hp_prev := by
      rw [slotPref_eq]; congr 1
      have hdrop : n ≤ (stateBits.drop (hp_prev * n)).length := by
        rw [List.length_drop, hstateBits_len]
        have hmul := Nat.mul_le_mul_right n (show hp_prev + 1 ≤ Se from hp_lt)
        rw [Nat.add_mul, Nat.one_mul] at hmul; simp only [eStateLen_eq, Se, S, n] at hmul ⊢; omega
      refine List.ext_getElem (by rw [List.length_ofFn, List.length_take, min_eq_left hdrop])
          fun i hi1 _ => ?_
      have hin_st : hp_prev * n + i < eStateLen n S := by
        have hmul := Nat.mul_le_mul_right n hp_lt; simp only [List.length_ofFn] at hi1
        rw [Nat.succ_mul] at hmul; simp only [eStateLen_eq, S, n] at hmul ⊢; omega
      rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn,
        ← List.getD_eq_getElem stateBits false (by rw [hstateBits_len]; exact hin_st),
        hstateBits_eq, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hin_st),
        List.getElem_ofFn, add_assoc]
    rw [← hsub, hslot_prev]
  have hcand_good :
      (bfsCandidates n k Se stateBits)[j_good]'(by rw [hcands_len]; exact hj_good_lt) =
        b_next := by
    rw [show b_next = b_max.take k ++ [bk] from
      List.take_succ_eq_append_getElem (hb_len.symm ▸ hk_dv), ← hpref_prev]
    cases hb' : bk
    · simpa [j_good, hb'] using bfsCandidates_getElem_even (S := Se) hp_lt
    · simpa [j_good, hb'] using bfsCandidates_getElem_odd (S := Se) hp_lt
  let selIn := inBits ++ List.ofFn cBits ++ List.ofFn aBits
  let cB := (selIn.drop (eInW n S)).take (eQ S); let aB :=
    (selIn.drop (eInW n S + eQ S)).take (eQ S)
  have hin_len : inBits.length = eInW n S := by
    have hbs : (bitSelector n k).length = n := by simp [bitSelector_eq]; omega
    rw [hinBits_eq, List.length_append, List.length_append, List.length_ofFn,
      List.length_ofFn, hbs]; simp only [eInW_eq, eStateLen_eq]; ring
  have hcB_eq : ∀ q : Fin (eQ S), cB.getD q.1 false = cBits q := fun q => by
    dsimp only [cB, selIn]
    rw [List.append_assoc, List.drop_append_of_le_length hin_len.ge,
      List.drop_of_length_le hin_len.le,
      List.nil_append, List.take_append_of_le_length (by rw [List.length_ofFn]),
      List.take_of_length_le (by rw [List.length_ofFn]),
      List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact q.2), List.getElem_ofFn]
  have haB_eq : ∀ q : Fin (eQ S), aB.getD q.1 false = aBits q := fun q => by
    have hlen_in_c : (inBits ++ List.ofFn cBits).length = eInW n S + eQ S := by
      rw [List.length_append, hin_len, List.length_ofFn]
    dsimp only [aB, selIn]
    rw [List.drop_append_of_le_length hlen_in_c.ge, List.drop_of_length_le hlen_in_c.le,
      List.nil_append, List.take_of_length_le (by rw [List.length_ofFn]),
      List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact q.2), List.getElem_ofFn]
  let mkQ (j : ℕ) (hj : j < 2 * Se) : Fin (eQ S) := ⟨p_star * (2 * Se) + j, eQ_idx_lt hp_star_lt hj⟩
  let qGood := mkQ j_good hj_good_lt
  have hcB_good : cB.getD (p_star * (2 * Se) + j_good) false = true := by
    rw [hcB_eq qGood, hc_good qGood (hq_conf ⟨j_good, hj_good_lt⟩),
      hqGood_prob ⟨j_good, hj_good_lt⟩ hcand_good]
  have haB_good : aB.getD (p_star * (2 * Se) + j_good) false = true := by
    rw [haB_eq qGood, ha_good qGood (mem_filter.mpr
        ⟨hq_conf ⟨j_good, hj_good_lt⟩, hqGood_prob ⟨j_good, hj_good_lt⟩ hcand_good⟩),
      hq_mod qGood ⟨j_good, hj_good_lt⟩ rfl,
      List.getD_eq_getElem _ _ (by rw [hcands_len]; exact hj_good_lt), hcand_good]
    exact @decide_eq_true _ (Classical.propDecidable _) hsat_y
  let accList := ((List.range (2 * Se)).filter fun j =>
    cB.getD (p_star * (2 * Se) + j) false && aB.getD (p_star * (2 * Se) + j) false).map fun j =>
      (bfsCandidates n k Se stateBits).getD j []
  have hbnext_in : b_next ∈ accList := by
    rw [← hcand_good, ← List.getD_eq_getElem _ [] (by rw [hcands_len]; exact hj_good_lt)]
    exact List.mem_map.mpr ⟨j_good, List.mem_filter.mpr
      ⟨List.mem_range.mpr hj_good_lt, Bool.and_eq_true_iff.mpr ⟨hcB_good, haB_good⟩⟩, rfl⟩
  have hacc_len : ∀ b ∈ accList, b.length = k + 1 := by
    intro b hb; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    have hjlt : j < 2 * Se := List.mem_range.mp (List.mem_filter.mp hj).1
    rw [List.getD_eq_getElem _ _ (by rw [hcands_len]; exact hjlt)]
    exact getElem_bfsCandidates_length_eq hk_lt.le hstateBits_len (List.getElem_mem _)
  have hacc_max : ∀ b ∈ accList, lexLt b_next b = false := by
    intro b hb; by_contra hnt
    have hlt_b : lexLt b_next b = true := Bool.eq_true_of_not_eq_false hnt
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb; obtain ⟨hj_rng, hba⟩ := List.mem_filter.mp hj
    have hjlt : j < 2 * Se := List.mem_range.mp hj_rng; simp only [Bool.and_eq_true] at hba
    let qj := mkQ j hjlt; have hqj_conf : qj ∈ M_conf := hq_conf ⟨j, hjlt⟩
    have hc_j : goodConf qj = true := by rw [← hc_good qj hqj_conf, ← hcB_eq qj]; exact hba.1
    have ha_true : @decide (encCNF (padCNFTo (assignPrefix φ
        ((bfsCandidates n k Se stateBits).getD (qj.1 % (2 * Se)) [])) (satPadLen n)) ∈
        encCNF '' SAT) (Classical.propDecidable _) = true := by
      rw [← ha_good qj (mem_filter.mpr ⟨hqj_conf, hc_j⟩), ← haB_eq qj]; exact hba.2
    rw [hq_mod qj ⟨j, hjlt⟩ rfl] at ha_true
    obtain ⟨ψ, hψ_sat, hψ_eq⟩ := @of_decide_eq_true _ (Classical.propDecidable _) ha_true
    have hclen : ((bfsCandidates n k Se stateBits).getD j []).length = k + 1 := by
      rw [List.getD_eq_getElem _ _ (by rw [hcands_len]; exact hjlt)]
      exact getElem_bfsCandidates_length_eq hk_lt.le hstateBits_len (List.getElem_mem _)
    exact hmax (k + 1) (by omega) _ hclen hlt_b
      ((mem_SAT_padCNFTo_iff ..).mp (by rw [← encCNF.injective hψ_eq]; exact hψ_sat))
  have hfold_eq : accList.foldl pickWordMax none = some b_next :=
    foldl_pickWordMax_eq_some_of_max hacc_len hbnext_in hacc_max
  have hsel_eq : expSelFn n S selIn =
      ((List.range Se).map (bfsSelSlot n Se (bfsCandidates n k Se stateBits) cB aB)).flatten := by
    rw [expSelFn_eq]; dsimp only
    have htake_inW : selIn.take (eInW n S) = inBits := by
      dsimp only [selIn]
      rw [List.append_assoc, List.take_append_of_le_length hin_len.ge,
        List.take_of_length_le hin_len.le]
    rw [htake_inW, hinBits_take, hdrop_k, count_true_bitSelector, cnfDecoder.decode_enc]
    have hst_take : (inBits.drop (2 * n)).take (expS S * n) = stateBits := by
      rw [← hstateBits_drop]; exact List.take_of_length_le hstateBits_len.le
    rw [decide_eq_true ⟨rfl, hk_dv⟩]; simp only [ite_true]
    dsimp only [Se, cB, aB]; simp only [eInW_eq, eStateLen_eq]; rw [hst_take]
  have hslot_out : ∀ i < n, ((expSelFn n S selIn).getD (p_star * n + i) false) =
      (b_next ++ List.replicate n false).getD i false := by
    intro i hi
    have hmap_len : ∀ z ∈ (List.range Se).map
        (bfsSelSlot n Se (bfsCandidates n k Se stateBits) cB aB), z.length = n := fun z hz => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz; rw [bfsSelSlot_eq]; dsimp only
      cases (((List.range (2 * Se)).filter _).map _).foldl pickWordMax none with
      | none => simp | some b' => simp [List.length_take]
    rw [hsel_eq, getD_flatten_uniform _ hmap_len
      (by simp only [List.length_map, List.length_range]; exact hp_star_lt) hi]
    simp only [List.getElem_map, List.getElem_range]
    change (bfsSelSlot n Se _ cB aB p_star).getD i false = _; rw [bfsSelSlot_eq]
    change (match accList.foldl pickWordMax none with
      | none => List.replicate n false | some b => (b ++ List.replicate n false).take n).getD
        i false = _
    rw [hfold_eq]
    have hlen_bn : n ≤ (b_next ++ List.replicate n false).length := by
      rw [List.length_append, List.length_replicate]; omega
    rw [List.getD_eq_getElem _ _ (by rw [List.length_take, min_eq_left hlen_bn]; exact hi),
      List.getD_eq_getElem _ _ (lt_of_lt_of_le hi hlen_bn), List.getElem_take]
  rw [show min (k + 1) φ.distinctVars.length = k + 1 from min_eq_left hk_dv]
  refine List.ext_getElem (by
    rw [List.length_take, List.length_ofFn, List.length_take, hb_len,
      min_eq_left (Nat.succ_le_of_lt hk_dv), min_eq_left (Nat.succ_le_of_lt hk_lt)])
    fun i hi1 _ => ?_
  have hik : i < k + 1 := by
    rw [List.length_take, List.length_ofFn, min_eq_left (Nat.succ_le_of_lt hk_lt)] at hi1; exact hi1
  simp only [List.getElem_take, List.getElem_ofFn]; rw [eOutOff_eq] at hZ'_out
  have hp_in : p_star * n + i < eStateLen a.1.1 a.1.2 := by
    have hmul := Nat.mul_le_mul_right n (show p_star + 1 ≤ Se from hp_star_lt)
    rw [Nat.succ_mul] at hmul; simp only [eStateLen_eq, Se, n, S] at hmul ⊢; omega
  rw [add_assoc, show p_star * a.1.1 + i = p_star * n + i from rfl, hZ'_out (p_star * n + i) hp_in,
    show expSelFn a.1.1 a.1.2 (inBits ++ List.ofFn cBits ++ List.ofFn aBits) =
      expSelFn n S selIn from rfl,
    hslot_out i (lt_of_lt_of_le hik hk_lt),
    List.getD_append _ _ _ _ (by rw [hb_next_len]; exact hik),
    List.getD_eq_getElem _ _ (by rw [hb_next_len]; exact hik)]
  simp only [b_next, List.getElem_take]

private lemma eStep_succ {t : List Bool →
    ℕ} {δ₀ : ℝ} {a : ExpParam} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2)
    (φ : CNF ℕ) (hn_eq : (encCNF φ).length = a.1.1) (hK_le : ∀ b : List Bool,
      t (encCNF (padCNFTo (assignPrefix φ b) (satPadLen a.1.1))) ≤ a.2)
    (hle : ∀ b : List Bool, b.length ≤ φ.distinctVars.length → (assignPrefix φ b).Satisfiable →
      QicFnTimeBoundedWithGap (encCNF '' SAT) t δ₀
        (encCNF (padCNFTo (assignPrefix φ b) (satPadLen a.1.1))) ≤ expB a.1.2)
    (b_max : List Bool) (hb_len : b_max.length = φ.distinctVars.length)
    (hbsat : (assignPrefix φ b_max).Satisfiable)
    (hmax : ∀ k ≤ b_max.length, ∀ b' : List Bool, b'.length = k →
      lexLt (b_max.take k) b' = true → ¬ (assignPrefix φ b').Satisfiable)
    (k : ℕ) (hk_lt : k < a.1.1) :
    let err : ℝ := (1 - 2 * δ₀ ^ 2) ^ (eR a.1.1 a.1.2 δ₀)
    (eQ a.1.2 : ℝ) * err ≤ 1 / 32 →
    ∀ Z ∈ @Finset.filter _ (eInv δ₀ a φ b_max k) (Classical.decPred _) univ,
      (1 - (eQ a.1.2 : ℝ) * err) ^ 2 ≤
        measureProb (Circuit.eval (Circuit.ofCodes (expBfsWidth δ₀ a.1.1 a.1.2 a.2)
          (eRoundAt δ₀ a k)) (ket Z))
          (@Finset.filter _ (eInv δ₀ a φ b_max (k + 1)) (Classical.decPred _) univ) := by
  classical
  set n := a.1.1; set S := a.1.2; set K := a.2; set Se := expS S
  intro err hq_err_le Z hZ
  have herr_nn : 0 ≤ err := pow_nonneg (by nlinarith) _
  obtain ⟨hZx, hZ_ge, hp_prev, hp_lt, hslot_prev⟩ := (mem_filter.mp hZ).2
  let inBits : List Bool := (List.ofFn fun i : Fin n => readBit Z i.1) ++ bitSelector n k ++
    (List.ofFn fun i : Fin (eStateLen n S) => readBit Z (eInOff δ₀ a k + i.1))
  have hinBits_take : inBits.take n = encCNF φ := by
    rw [show inBits = (List.ofFn fun i : Fin n => readBit Z i.1) ++
      (bitSelector n k ++ List.ofFn fun i : Fin (eStateLen n S) =>
        readBit Z (eInOff δ₀ a k + i.1)) by simp [inBits, List.append_assoc],
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    refine List.ext_getElem (by simp [hn_eq]) fun i hi1 _ => ?_
    simp only [List.getElem_ofFn]; rw [hZx i (by simpa using hi1), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa [hn_eq] using hi1)]; rfl
  have hdrop_k : (inBits.drop n).take n = bitSelector n k := by
    have hlen_bs : (bitSelector n k).length = n := by simp [bitSelector_eq]; omega
    rw [show inBits = (List.ofFn fun i : Fin n => readBit Z i.1) ++
      (bitSelector n k ++ List.ofFn fun i : Fin (eStateLen n S) =>
        readBit Z (eInOff δ₀ a k + i.1)) by simp [inBits, List.append_assoc],
      List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
      List.nil_append, List.take_append_of_le_length hlen_bs.ge, List.take_of_length_le hlen_bs.le]
  have hcount_k : ((inBits.drop n).take n).count true = k := by rw [hdrop_k, count_true_bitSelector]
  let stateBits : List Bool := inBits.drop (2 * n)
  have hstateBits_eq : stateBits =
      List.ofFn fun i : Fin (eStateLen n S) => readBit Z (eInOff δ₀ a k + i.1) := by
    have hlen2 : (bitSelector n k).length = n := by simp [bitSelector_eq]; omega
    dsimp only [stateBits, inBits]
    rw [List.drop_append_of_le_length (by simp [hlen2]; omega),
      List.drop_of_length_le (by simp [hlen2]; omega), List.nil_append]
  have hstateBits_len : stateBits.length = eStateLen n S := by rw [hstateBits_eq, List.length_ofFn]
  let cands := bfsCandidates n k Se stateBits; let progs := expProgs S
  have hcands_len : cands.length = 2 * Se := length_bfsCandidates n k Se stateBits
  have hprogs_len : progs.length = Se := (expS_eq S).symm
  let pairFn : List Bool → List Bool → List Bool := fun P cand =>
    let y := encCNF (padCNFTo (assignPrefix φ cand) (satPadLen n))
    simQueryInp (eW n K) K (parseSimCircuit P y K (max 2 (satPadLen n)) (eW n K) K).2 y
  let L_pairs := progs.flatMap fun P => cands.map fun cand => pairFn P cand
  have hL_len : L_pairs.length = eQ S := by
    simp only [L_pairs, List.length_flatMap, List.length_map, hcands_len,
      List.map_const', List.sum_replicate, hprogs_len, smul_eq_mul, eQ_eq, Se]
  let inp : Fin (eQ S) → List Bool := fun q => L_pairs.getD q.1 []
  have hinp_len : ∀ q : Fin (eQ S), (inp q).length ≤ eBase n K := fun q => by
    change (L_pairs.getD q.1 []).length ≤ eBase n K; rw [List.getD_eq_getElem _ _ (by omega)]
    obtain ⟨P, _, cand, _, hmem⟩ := by
      have h := List.getElem_mem (l := L_pairs) (n := q.1) (by omega)
      simpa only [L_pairs, List.mem_flatMap, List.mem_map] using h
    rw [← hmem]; exact (length_simQueryInp ..).le
  have hprep_inp : ∀ q : Fin (eQ S), ∀ i < eBase n K,
      (expPrepFn n S K inBits).getD (q.1 * eBase n K + i) false = (inp q).getD i false := by
    intro q i hi
    have hbfs : expPrepFn n S K inBits = L_pairs.flatten := by
      rw [expPrepFn_eq, bfsQueryYs_eq]; dsimp only
      rw [hinBits_take, hcount_k, cnfDecoder.decode_enc]
      simp [progs, Se, cands, stateBits, L_pairs, pairFn, List.map_map, Function.comp_def]
    rw [hbfs, getD_flatten_uniform L_pairs (fun z hz => by
      simp only [L_pairs, List.mem_flatMap, List.mem_map] at hz
      obtain ⟨P, _, cand, _, rfl⟩ := hz; exact length_simQueryInp ..) (by omega) hi]
    dsimp only [inp]; rw [List.getD_eq_getElem L_pairs [] (by omega)]
  have hbound_out : eOutOff δ₀ a k + eStateLen n S ≤ expBfsWidth δ₀ n S K := by
    have h1 : eInOff δ₀ a (k + 1) ≤ eInOff δ₀ a a.1.1 := by
      simp only [eInOff_eq]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk_lt) a.1.1
    rw [eOutOff_eq, show expBfsWidth δ₀ n S K = eResBit δ₀ a + 1 from rfl,
      show eStateLen n S = eStateLen a.1.1 a.1.2 from rfl]
    simp only [eResBit_eq, eFinOff_eq]; omega
  by_cases hk_vars : φ.distinctVars.length ≤ k
  · have hr := roundStep_prob (N := expBfsWidth δ₀ n S K) (n := n) (stateLen := eStateLen n S)
      (inOff := eInOff δ₀ a k) (rBase := eRBase δ₀ a k) (k := k) (inW := eInW n S)
      (Z_prep := eZPrep a) (outBuf := eOutBuf δ₀ a k) (o₁ := eO1 δ₀ a k) (o₂ := eO2 δ₀ a k)
      (w₀ := eW0 n S K δ₀) (base := eBase n K) (Q := eQ S) (W := eW n K) (K := K)
      (r := eR n S δ₀) (err := err) (selectIn := eSelectIn δ₀ a k) (selInW := eSelInW n S)
      (Z_sel := eZSel a) (outOff := eOutOff δ₀ a k)
      (mkExpBFSCircs.prepCirc a) (mkExpBFSCircs.selCirc a) hk_lt.le (eQ_pos S)
      (eBase_le_w0 n S K δ₀) (eW0_pos n S K δ₀) rfl (by simp only [eInOff_eq]; omega) le_rfl rfl rfl
      le_rfl le_rfl le_rfl le_rfl rfl rfl le_rfl hbound_out Z hZ_ge inBits rfl (expPrepFn n S K)
      (fun v j => mkExpBFSCircs.hprepEval a v j) (expSelFn n S)
      (fun v j => mkExpBFSCircs.hselEval a v j) inp hprep_inp hinp_len ∅ ∅ (fun _ => false)
      (fun _ => false) (by simp) (by simp) (by simp) (eInv δ₀ a φ b_max (k + 1)) (by
        intro cBits aBits _ _ Z' hZ'_lt hZ'_out hZ'_ge
        refine ⟨fun i hi => by
          rw [hZ'_lt i (by simp only [eRBase_eq, eInOff_eq]; omega), hZx i hi],
          fun q hq => hZ'_ge q (by rw [eOutOff_eq]; exact hq), hp_prev, hp_lt, ?_⟩
        have hsel_eq : expSelFn n S (inBits ++ List.ofFn cBits ++ List.ofFn aBits) = stateBits := by
          rw [expSelFn_eq]; dsimp only
          have hin_len : inBits.length = eInW n S := by
            have hbs : (bitSelector n k).length = n := by simp [bitSelector_eq]; omega
            rw [List.length_append, List.length_append, List.length_ofFn, List.length_ofFn, hbs]
            simp only [eInW_eq, eStateLen_eq]; ring
          rw [List.append_assoc, List.take_append_of_le_length hin_len.ge,
            List.take_of_length_le hin_len.le, hinBits_take, hdrop_k, count_true_bitSelector,
            cnfDecoder.decode_enc, ite_eq_right (by simp [Nat.not_lt.mpr hk_vars]),
            List.take_of_length_le hstateBits_len.le,
            List.take_append_of_le_length hstateBits_len.ge,
              List.take_of_length_le hstateBits_len.le]
        rw [show min (k + 1) φ.distinctVars.length = min k φ.distinctVars.length by omega]
        refine Eq.trans (congrArg (List.take _) (List.ext_getElem (by simp) fun i hi1 _ => ?_))
          hslot_prev
        have hin_i : hp_prev * n + i < eStateLen n S := by
          have := Nat.mul_le_mul_right n (show hp_prev + 1 ≤ Se from hp_lt)
          rw [Nat.add_mul, Nat.one_mul] at this
          have hi_n : i < n := by simpa using hi1
          dsimp only [Se] at this ⊢; simp only [eStateLen_eq] at this ⊢; omega
        simp only [List.getElem_ofFn]; rw [eOutOff_eq] at hZ'_out
        rw [add_assoc, hZ'_out (hp_prev * n + i) hin_i, hsel_eq, hstateBits_eq,
          List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hin_i)]
        simp only [List.getElem_ofFn, add_assoc]; rfl)
    exact (show (1 - (eQ S : ℝ) * err) ^ 2 ≤ (1 - (∅ : Finset (Fin (eQ S))).card * err) *
        (1 - (∅ : Finset (Fin (eQ S))).card * err) by
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, mul_one]
      have h0 : 0 ≤ (eQ S : ℝ) * err := by positivity
      have h32 : (eQ S : ℝ) * err ≤ 1 / 32 := hq_err_le
      nlinarith).trans hr.2
  · have hk_dv : k < φ.distinctVars.length := Nat.lt_of_not_le hk_vars
    have hp_get : ∀ (p : Fin Se) (j : Fin (2 * Se)),
        inp ⟨p.1 * (2 * Se) + j.1, eQ_idx_lt p.2 j.2⟩ =
          pairFn (progs[p.1]'(hprogs_len.symm ▸ p.2)) (cands[j.1]'(hcands_len.symm ▸ j.2)) := by
      intro p j; have hq_lt : p.1 * (2 * Se) + j.1 < L_pairs.length :=
        hL_len.symm ▸ eQ_idx_lt p.2 j.2
      change L_pairs.getD (p.1 * (2 * Se) + j.1) [] = _; rw [List.getD_eq_getElem _ _ hq_lt]
      exact getElem_flatMap_u cands (2 * Se) hcands_len pairFn progs (hprogs_len.symm ▸ p.2) j.2
    let b_next : List Bool := b_max.take (k + 1)
    have hsat_next : assignPrefix φ b_next ∈ SAT := by
      obtain ⟨σ, hφσ, hbits⟩ := (mem_SAT_assignPrefix_iff φ b_max).mp hbsat
      refine (mem_SAT_assignPrefix_iff φ b_next).mpr ⟨σ, hφσ, fun i hi => ?_⟩
      have hi_dv : i < min φ.distinctVars.length b_max.length := by rw [hb_len, min_self]; omega
      simpa [b_next, List.getElem_take] using hbits i hi_dv
    set y_next : List Bool := encCNF (padCNFTo (assignPrefix φ b_next) (satPadLen n))
    have hy_next_len : y_next.length = satPadLen n :=
      length_encCNF_padCNFTo
        ((length_encCNF_assignPrefix_le φ b_next).trans_eq (congrArg satPadLen hn_eq))
    have hy_next_sat : y_next ∈ encCNF '' SAT := ⟨_, (mem_SAT_padCNFTo_iff ..).mpr hsat_next, rfl⟩
    have hqic_next := hle b_next (by simp [b_next, hb_len]) hsat_next
    obtain ⟨P_star, hP_len, hP_cons, U_star, hU_gen, hU_true⟩ :=
      QicFnTimeBoundedWithGap_le_natCast_iff.mp hqic_next
    rw [hy_next_len] at hU_gen
    have hU_gen_K : GeneratesCircuitWithinFor P_star y_next K U_star (max 2 (satPadLen n)) := by
      obtain ⟨out, hout, hdecU, hwfU⟩ := hU_gen
      exact ⟨out, condUniversalTMRunFor_mono P_star y_next (hK_le b_next) hout, hdecU, hwfU⟩
    have hP_mem : P_star ∈ progs := by
      dsimp only [progs]; rw [expProgs_eq]; exact mem_allEnumBitsLe.mpr hP_len
    obtain ⟨p_star, hp_star_lt, hp_star_eq⟩ := List.getElem_of_mem hP_mem
    have hpStarS : p_star < Se := hprogs_len ▸ hp_star_lt
    let pStarFin : Fin Se := ⟨p_star, hpStarS⟩
    let M_conf : Finset (Fin (eQ S)) :=
      univ.filter fun q => ∃ j : Fin (2 * Se), q.1 = p_star * (2 * Se) + j.1
    let goodConf : Fin (eQ S) → Bool := fun q =>
      let y := encCNF (padCNFTo (assignPrefix φ (cands.getD (q.1 % (2 * Se)) [])) (satPadLen n))
      decide (1 / 2 + δ₀ < (parseSimCircuit P_star y K (max 2 (satPadLen n))
        (eW n K) K).qubitProb y 0 true)
    let M_ans : Finset (Fin (eQ S)) := M_conf.filter fun q => goodConf q = true
    have hM_ans_card : M_ans.card ≤ eQ S := (Finset.card_le_univ _).trans (by simp)
    have hq_pair : ∀ (q : Fin (eQ S)) (j : Fin (2 * Se)),
        q.1 = p_star * (2 * Se) + j.1 → q.1 % (2 * Se) = j.1 ∧
          cands.getD (q.1 % (2 * Se)) [] = cands[j.1]'(by rw [hcands_len]; exact j.2) ∧
          inp q = (let y := encCNF (padCNFTo (assignPrefix φ
            (cands[j.1]'(by rw [hcands_len]; exact j.2))) (satPadLen n))
            simQueryInp (eW n K) K
              (parseSimCircuit P_star y K (max 2 (satPadLen n)) (eW n K) K).2 y) := by
      intro q j hjq
      have hjmod : q.1 % (2 * Se) = j.1 := by
        rw [hjq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      have hqeq : q = ⟨pStarFin.1 * (2 * Se) + j.1, eQ_idx_lt pStarFin.2 j.2⟩ := Fin.ext hjq
      refine ⟨hjmod, by rw [hjmod, List.getD_eq_getElem _ _ (by rw [hcands_len]; exact j.2)], ?_⟩
      rw [hqeq, hp_get pStarFin j, hp_star_eq]
    have hparse_j : ∀ j : Fin (2 * Se),
        let y := encCNF (padCNFTo (assignPrefix φ
          (cands[j.1]'(hcands_len.symm ▸ j.2))) (satPadLen n))
        ∃ U' : QuantumCircuitDesc, U'.WellFormed (max 2 (satPadLen n)) ∧ U'.1 ≤ eW n K ∧
          U'.2.length ≤ K ∧ y.length = satPadLen n ∧ y.length ≤ U'.1 ∧ 2 ≤ U'.1 ∧
          parseSimCircuit P_star y K (max 2 (satPadLen n)) (eW n K) K = U' ∧
          (1 / 2 + δ₀ < U'.qubitProb y 0 true ∨ 1 / 2 + δ₀ < U'.qubitProb y 0 false) ∧
          (1 / 2 + δ₀ < U'.qubitProb y 0 true →
            1 / 2 + δ₀ < U'.qubitProb y 1 (charBit (encCNF '' SAT) y)) := by
      intro j y
      have hy_len : y.length = satPadLen n :=
        length_encCNF_padCNFTo
          ((length_encCNF_assignPrefix_le _ _).trans_eq (congrArg satPadLen hn_eq))
      obtain ⟨U', ⟨out', hout', hdec', hwf'⟩, h1', h2'⟩ := hP_cons y
      have hgen_K : GeneratesCircuitWithinFor P_star y K U' (max 2 (satPadLen n)) := by
        rw [hy_len] at hwf'
        exact ⟨out', condUniversalTMRunFor_mono P_star y (hK_le _) hout', hdec', hwf'⟩
      obtain ⟨hwf'', hUW', hUK', hUeq⟩ := eParseSim_eq hy_len hgen_K
      exact ⟨U', hwf'', hUW', hUK', hy_len, hy_len ▸ (le_max_right 2 _).trans hwf''.2.1,
        (le_max_left 2 _).trans hwf''.2.1, hUeq, h1', h2'⟩
    have hconf_err : ∀ q ∈ M_conf,
        (if goodConf q then acceptProb (eW0 n S K δ₀) (simConfCodes (eW n K) K (eR n S δ₀)) (inp q)
         else 1 - acceptProb (eW0 n S K δ₀) (simConfCodes (eW n K) K (eR n S δ₀)) (inp q)) ≥
           1 - err := by
      intro q hq; obtain ⟨j, hjq⟩ := (mem_filter.mp hq).2; obtain ⟨_, hcget, hq_inp⟩ :=
        hq_pair q j hjq
      let y := encCNF (padCNFTo (assignPrefix φ (cands[j.1]'(hcands_len.symm ▸ j.2))) (satPadLen n))
      obtain ⟨U', hwf'', hUW', hUK', _, hwf'_req, _, hUeq, h1', _⟩ := hparse_j j
      have hgc : goodConf q = decide (1 / 2 + δ₀ < U'.qubitProb y 0 true) := by
        dsimp only [goodConf]; rw [hcget]
        change decide (1 / 2 + δ₀ < (parseSimCircuit P_star y K (max 2 (satPadLen n))
          (eW n K) K).qubitProb y 0 true) = _; rw [hUeq]
      rw [hq_inp, hgc]; dsimp only; rw [hUeq]
      by_cases hgt : 1 / 2 + δ₀ < U'.qubitProb y 0 true
      · simp only [decide_eq_true hgt, ↓reduceIte]
        exact one_sub_le_acceptProb_simConfCodes hwf'' hUW' hUK' hwf'_req hδ0 hδ1 hgt.le
      · simp only [decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte]
        rcases h1' with htrue | hfalse
        · exact absurd htrue hgt
        · have hbound := acceptProb_simConfCodes_le (r := eR n S δ₀) hwf'' hUW' hUK'
            hwf'_req hδ0 hδ1 hfalse.le; linarith
    have hans_err : ∀ q ∈ M_ans,
        (if @decide (encCNF (padCNFTo (assignPrefix φ (cands.getD (q.1 % (2 * Se)) []))
            (satPadLen n)) ∈ encCNF '' SAT) (Classical.propDecidable _)
         then acceptProb (eW0 n S K δ₀) (simAnsCodes (eW n K) K (eR n S δ₀)) (inp q)
         else 1 - acceptProb (eW0 n S K δ₀) (simAnsCodes (eW n K) K (eR n S δ₀)) (inp q)) ≥
          1 - err := by
      intro q hq; obtain ⟨hq_m, hq_g⟩ := mem_filter.mp hq
      obtain ⟨j, hjq⟩ := (mem_filter.mp hq_m).2; obtain ⟨_, hcget, hq_inp⟩ := hq_pair q j hjq
      let y := encCNF (padCNFTo (assignPrefix φ (cands[j.1]'(hcands_len.symm ▸ j.2))) (satPadLen n))
      obtain ⟨U', hwf'', hUW', hUK', _, hwf'_req, hU2, hUeq, _, h2'⟩ := hparse_j j
      have hgc : 1 / 2 + δ₀ < U'.qubitProb y 0 true := by
        dsimp only [goodConf] at hq_g; rw [hcget] at hq_g
        change decide (1 / 2 + δ₀ < (parseSimCircuit P_star y K (max 2 (satPadLen n))
          (eW n K) K).qubitProb y 0 true) = true at hq_g
        rwa [hUeq, decide_eq_true_eq] at hq_g
      have hprob := h2' hgc; rw [hcget, hq_inp]; dsimp only; rw [hUeq]
      change (if @decide (y ∈ encCNF '' SAT) (Classical.propDecidable _) then _ else _) ≥ 1 - err
      by_cases hy_mem : y ∈ encCNF '' SAT
      · rw [show charBit (encCNF '' SAT) y = true by simp [charBit_eq, hy_mem]] at hprob
        simp only [@decide_eq_true _ (Classical.propDecidable _) hy_mem, ↓reduceIte]
        exact one_sub_le_acceptProb_simAnsCodes hwf'' hUW' hUK' hU2 hwf'_req hδ0 hδ1 hprob.le
      · rw [show charBit (encCNF '' SAT) y = false by simp [charBit_eq, hy_mem]] at hprob
        simp only [@decide_eq_false _ (Classical.propDecidable _) hy_mem, Bool.false_eq_true,
          ↓reduceIte]
        have hbound := acceptProb_simAnsCodes_le (r := eR n S δ₀) hwf'' hUW' hUK' hU2
          hwf'_req hδ0 hδ1 hprob.le; linarith
    have hqGood_prob : ∀ j : Fin (2 * Se),
        (bfsCandidates n k Se stateBits)[j.1]'(by rw [length_bfsCandidates]; exact j.2) = b_next →
        goodConf ⟨p_star * (2 * Se) + j.1, eQ_idx_lt hpStarS j.2⟩ = true := by
      intro j hj_eq
      have hcget := (hq_pair ⟨p_star * (2 * Se) + j.1, eQ_idx_lt hpStarS j.2⟩ j rfl).2.1
      rw [show cands[j.1]'(hcands_len.symm ▸ j.2) = b_next from hj_eq] at hcget
      dsimp only [goodConf]; rw [hcget]
      change decide (1 / 2 + δ₀ < (parseSimCircuit P_star y_next K (max 2 (satPadLen n))
        (eW n K) K).qubitProb y_next 0 true) = true
      rw [(eParseSim_eq hy_next_len hU_gen_K).2.2.2, decide_eq_true_eq]; exact hU_true
    have hr := roundStep_prob (N := expBfsWidth δ₀ n S K) (n := n) (stateLen := eStateLen n S)
      (inOff := eInOff δ₀ a k) (rBase := eRBase δ₀ a k) (k := k) (inW := eInW n S)
      (Z_prep := eZPrep a) (outBuf := eOutBuf δ₀ a k) (o₁ := eO1 δ₀ a k) (o₂ := eO2 δ₀ a k)
      (w₀ := eW0 n S K δ₀) (base := eBase n K) (Q := eQ S) (W := eW n K) (K := K)
      (r := eR n S δ₀) (err := err) (selectIn := eSelectIn δ₀ a k) (selInW := eSelInW n S)
      (Z_sel := eZSel a) (outOff := eOutOff δ₀ a k)
      (mkExpBFSCircs.prepCirc a) (mkExpBFSCircs.selCirc a) hk_lt.le (eQ_pos S)
      (eBase_le_w0 n S K δ₀) (eW0_pos n S K δ₀) rfl (by simp only [eInOff_eq]; omega) le_rfl rfl rfl
      le_rfl le_rfl le_rfl le_rfl rfl rfl le_rfl hbound_out Z hZ_ge inBits rfl (expPrepFn n S K)
      (fun v j => mkExpBFSCircs.hprepEval a v j) (expSelFn n S)
      (fun v j => mkExpBFSCircs.hselEval a v j) inp hprep_inp hinp_len M_conf M_ans goodConf
      (fun q => @decide (encCNF (padCNFTo (assignPrefix φ
        (cands.getD (q.1 % (2 * Se)) [])) (satPadLen n)) ∈ encCNF '' SAT)
        (Classical.propDecidable _))
      (le_trans (le_trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hM_ans_card) herr_nn) hq_err_le) (by norm_num))
      hconf_err hans_err (eInv δ₀ a φ b_max (k + 1))
      (fun cBits aBits hc_good ha_good Z' hZ'_lt hZ'_out hZ'_ge =>
        eStep_succ_post δ₀ a φ hk_lt b_max hb_len hmax hk_dv Z hZx hp_lt hslot_prev inBits rfl
          hinBits_take hdrop_k stateBits rfl hstateBits_eq hstateBits_len cands rfl p_star hpStarS
          hy_next_sat M_conf goodConf (fun j => mem_filter.mpr ⟨mem_univ _, j, rfl⟩)
          (fun q j hjq => (hq_pair q j hjq).1) hqGood_prob cBits aBits hc_good ha_good Z' hZ'_lt
          hZ'_out hZ'_ge)
    have hp2 : (1 - (eQ S : ℝ) * err) ^ 2 ≤
        (1 - (M_conf.card : ℝ) * err) * (1 - (M_ans.card : ℝ) * err) := by
      have h1 : 1 - (eQ S : ℝ) * err ≤ 1 - (M_conf.card : ℝ) * err := by
        gcongr; exact (Finset.card_le_univ _).trans (by simp)
      have h2 : 1 - (eQ S : ℝ) * err ≤ 1 - (M_ans.card : ℝ) * err := by gcongr
      rw [sq]; exact mul_le_mul h1 h2 (by linarith) (by linarith)
    exact hp2.trans hr.2

private lemma eMain_ind {t : List Bool →
    ℕ} {δ₀ : ℝ} {a : ExpParam} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2)
    (φ : CNF ℕ) (hn_eq : (encCNF φ).length = a.1.1)
    (hK_le : ∀ b : List Bool, t (encCNF (padCNFTo (assignPrefix φ b) (satPadLen a.1.1))) ≤ a.2)
    (hle : ∀ b : List Bool, b.length ≤ φ.distinctVars.length → (assignPrefix φ b).Satisfiable →
      QicFnTimeBoundedWithGap (encCNF '' SAT) t δ₀
        (encCNF (padCNFTo (assignPrefix φ b) (satPadLen a.1.1))) ≤ expB a.1.2)
    (b_max : List Bool) (hb_len : b_max.length = φ.distinctVars.length)
    (hbsat : (assignPrefix φ b_max).Satisfiable)
    (hmax : ∀ k ≤ b_max.length, ∀ b' : List Bool, b'.length = k →
      lexLt (b_max.take k) b' = true → ¬ (assignPrefix φ b').Satisfiable)
    (hq_err_le : (eQ a.1.2 : ℝ) * (1 - 2 * δ₀ ^ 2) ^ (eR a.1.1 a.1.2 δ₀) ≤ 1 / 32) :
    ∀ k ≤ a.1.1, (∀ Y : Fin (expBfsWidth δ₀ a.1.1 a.1.2 a.2) → Bool,
        (∃ j : Fin (expBfsWidth δ₀ a.1.1 a.1.2 a.2), eRBase δ₀ a k ≤ j.1 ∧ Y j = true) →
        (Circuit.eval (Circuit.ofCodes (expBfsWidth δ₀ a.1.1 a.1.2 a.2) (eRoundsUpTo δ₀ a k))
          (ket (inputState _ (encCNF φ)))).ofLp Y = 0) ∧
      (1 - (eQ a.1.2 : ℝ) * (1 - 2 * δ₀ ^ 2) ^ (eR a.1.1 a.1.2 δ₀)) ^ (2 * k) ≤
        measureProb (Circuit.eval (Circuit.ofCodes (expBfsWidth δ₀ a.1.1 a.1.2 a.2)
          (eRoundsUpTo δ₀ a k)) (ket (inputState _ (encCNF φ))))
          (@Finset.filter _ (eInv δ₀ a φ b_max k) (Classical.decPred _) univ) := by
  classical
  set n := a.1.1; set S := a.1.2; set K := a.2; set N := expBfsWidth δ₀ n S K
  set X0 : Fin N → Bool := inputState N (encCNF φ)
  let err : ℝ := (1 - 2 * δ₀ ^ 2) ^ (eR n S δ₀)
  intro k hk_le; induction k with
  | zero =>
    refine ⟨fun Y ⟨j, hj, hYt⟩ => ?_, ?_⟩
    · have hX0_j : X0 j = false := (readBit_fin X0 j).symm.trans
        (readBit_inputState_of_le (by simp only [eRBase_eq, eInOff_eq] at hj; omega))
      have hne : Y ≠ X0 := fun h => by rw [h, hX0_j] at hYt; cases hYt
      simp only [eRoundsUpTo_eq, List.range_zero, List.flatMap_nil, Circuit.ofCodes_nil,
        Circuit.eval_nil, ket_apply, hne, ↓reduceIte]
    · have hinv0 : eInv δ₀ a φ b_max 0 X0 := by
        have hxn : (encCNF φ).length ≤ N := by
          dsimp only [N]; simp only [expBfsWidth_eq, eResBit_eq, eFinOff_eq, eInOff_eq]; omega
        exact ⟨fun i _ => readBit_inputState hxn i, fun q hq =>
          readBit_inputState_of_le (by simp only [eRBase_eq, eInOff_eq] at hq; omega),
          0, expS_pos S, by simp only [Nat.zero_min, List.take_zero]⟩
      simp only [eRoundsUpTo_eq, List.range_zero, List.flatMap_nil, Nat.mul_zero, pow_zero,
        Circuit.ofCodes_nil, Circuit.eval_nil, measureProb]
      refine le_of_eq (Eq.symm ?_); rw [Finset.sum_eq_single X0]
      · simp only [ket_apply, ↓reduceIte, norm_one, sq, mul_one]
      · intro Y _ hne; simp only [ket_apply, hne, ↓reduceIte, norm_zero, sq, mul_zero]
      · intro hnot; exact absurd (mem_filter.mpr ⟨mem_univ _, hinv0⟩) hnot
  | succ k ih =>
    obtain ⟨ih_supp, ih_prob⟩ := ih (Nat.le_of_succ_le hk_le); have hk_lt : k < n := hk_le
    have hround_split : eRoundsUpTo δ₀ a (k + 1) = eRoundsUpTo δ₀ a k ++ eRoundAt δ₀ a k := by
      simp only [eRoundsUpTo_eq, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
    have hpow_mul : (1 - (eQ S : ℝ) * err) ^ (2 * (k + 1)) =
        (1 - (eQ S : ℝ) * err) ^ (2 * k) * (1 - (eQ S : ℝ) * err) ^ 2 := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    have hk_step := measureProb_append_zeroAbove (k := eRBase δ₀ a k) (N := N)
      (c1 := eRoundsUpTo δ₀ a k) (c2 := eRoundAt δ₀ a k) (X := X0) ih_supp
      (fun g hg => (eRound_wf δ₀ a k hk_lt g hg).2.1) (univ.filter (eInv δ₀ a φ b_max k))
      (fun Z hZ j hj => (readBit_fin Z j).symm.trans ((mem_filter.mp hZ).2.2.1 j.1 hj))
      (eInv δ₀ a φ b_max (k + 1)) ih_prob
      (eStep_succ hδ0 hδ1 φ hn_eq hK_le hle b_max hb_len hbsat hmax k hk_lt hq_err_le)
      (sq_nonneg _)
    refine ⟨fun Y ⟨j, hj, hYt⟩ => ?_, by rw [hround_split, hpow_mul]; exact hk_step⟩
    refine eval_ofCodes_eq_zero_of_target_lt (k := eRBase δ₀ a (k + 1)) (fun g hg => ?_)
      (ket X0) (fun Y' ⟨j', hj', hY't⟩ => ?_) ⟨j, hj, hYt⟩
    · obtain ⟨k', hk', hgk⟩ := List.mem_flatMap.mp hg
      have hwf := (eRound_wf δ₀ a k' (by have := List.mem_range.mp hk'; omega) g hgk).2.2
      rw [eOutOff_eq] at hwf
      have hle1 : eRBase δ₀ a (k' + 1) ≤ eRBase δ₀ a (k + 1) := by
        simp only [eRBase_eq, eInOff_eq]
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _
          (List.mem_range.mp hk')) n) _
      exact lt_of_lt_of_le hwf hle1
    · have hX0_j : X0 j' = false := (readBit_fin X0 j').symm.trans
        (readBit_inputState_of_le (by simp only [eRBase_eq, eInOff_eq] at hj'; omega))
      have hne : Y' ≠ X0 := fun h => by rw [h, hX0_j] at hY't; cases hY't
      simp only [ket_apply, hne, ↓reduceIte]

private lemma e_q_err_le (n S : ℕ) {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2) :
    let err : ℝ := (1 - 2 * δ₀ ^ 2) ^ (eR n S δ₀)
    (2 * (n : ℝ)) * ((eQ S : ℝ) * err) ≤ 1 / 32 ∧ (eQ S : ℝ) * err ≤ 1 / 32 := by
  intro err; have herr_nn : 0 ≤ err := pow_nonneg (by nlinarith) _
  have h2n : (2 * (n : ℝ)) * ((eQ S : ℝ) * err) ≤ 1 / 32 := by
    dsimp only [err]; rw [eR_eq, ← mul_assoc]; exact two_mul_log_error_bound hδ0 hδ1 (eQ_pos S)
  refine ⟨h2n, ?_⟩
  by_cases hn0 : n = 0
  · have herr_le : err ≤ ((2 : ℝ) ^ (Nat.log 2 (eQ S * 1) + 7))⁻¹ := by
      dsimp only [err]; rw [eR_eq, hn0, Nat.zero_add]
      exact one_sub_two_mul_sq_pow_le_inv_two_pow hδ0 hδ1 _
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (eQ S * 1)
    have h64 : 64 * eQ S ≤ 2 ^ (Nat.log 2 (eQ S * 1) + 7) := by
      rw [Nat.succ_eq_add_one] at hlt
      rw [show Nat.log 2 (eQ S * 1) + 7 = (Nat.log 2 (eQ S * 1) + 1) + 6 by omega, pow_add]; omega
    have hle1 : (eQ S : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (eQ S * 1) + 7) / 64 := by
      have : (64 : ℝ) * (eQ S : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (eQ S * 1) + 7) := by exact_mod_cast h64
      linarith
    have hp2 : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (eQ S * 1) + 7) := by positivity
    have hprod : (eQ S : ℝ) * err ≤ 1 / 64 :=
      (mul_le_mul hle1 herr_le herr_nn (by positivity)).trans_eq (by field_simp)
    linarith
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    nlinarith [mul_nonneg (Nat.cast_nonneg (eQ S)) herr_nn]

theorem expBfs_accept {t : List Bool → ℕ} {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2)
    (φ : CNF ℕ) {n S K : ℕ} (hn_eq : (encCNF φ).length = n)
    (hK_le : ∀ b : List Bool, t (encCNF (padCNFTo (assignPrefix φ b) (satPadLen n))) ≤ K)
    (hle : ∀ b : List Bool, b.length ≤ φ.distinctVars.length → (assignPrefix φ b).Satisfiable →
      QicFnTimeBoundedWithGap (encCNF '' SAT) t δ₀
        (encCNF (padCNFTo (assignPrefix φ b) (satPadLen n))) ≤ expB S)
    (hφ : φ ∈ SAT) :
    (2 / 3 : ℝ) ≤ acceptProb (expBfsWidth δ₀ n S K) (expBfsGates δ₀ n S K) (encCNF φ) := by
  classical
  let a : ExpParam := ((n, S), K); set N := expBfsWidth δ₀ n S K
  obtain ⟨b_max, hb_len, hbsat, hmax⟩ := exists_lexMaxSatAssign φ hφ
  obtain ⟨_, hq_err_le⟩ := e_q_err_le n S hδ0 hδ1
  let err : ℝ := (1 - 2 * δ₀ ^ 2) ^ (eR n S δ₀)
  obtain ⟨_, hn_prob⟩ := eMain_ind hδ0 hδ1 (a := a) φ hn_eq hK_le hle b_max hb_len hbsat hmax
    hq_err_le n le_rfl
  have hpow_ge : (2 / 3 : ℝ) ≤ (1 - (eQ S : ℝ) * err) ^ (2 * n) := by
    have hbern := one_sub_le_pow_two_mul (a := (eQ S : ℝ) * err)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by nlinarith) _)) (by linarith) n
    linarith
  have hfin_of_inv : ∀ Z : Fin N → Bool, eInv δ₀ a φ b_max n Z →
      classicalRun (eFinStage δ₀ a) Z ∈ accepting N := by
    intro Z ⟨hZx, hZ_ge, p, hp, hslot⟩
    refine (eFinEval_prob δ₀ a (encCNF φ) hn_eq Z hZx (fun q hq =>
      hZ_ge q (by simp only [eRBase_eq]; exact hq))).mpr ?_
    let st := List.ofFn fun i : Fin (eStateLen n S) => readBit Z (eInOff δ₀ a n + i.1)
    change expFinFn n S (encCNF φ ++ st) = [true]; rw [expFinFn_eq]; dsimp only
    rw [List.take_append_of_le_length hn_eq.ge, List.take_of_length_le hn_eq.le,
      List.drop_append_of_le_length hn_eq.ge, List.drop_of_length_le hn_eq.le, List.nil_append,
      cnfDecoder.decode_enc]
    have hv_le : φ.distinctVars.length ≤ n := hn_eq ▸ length_distinctVars_le φ
    have hok : ((List.range (expS S)).any fun q =>
        evalDistinctVars φ (((st.drop (q * n)).take n).take φ.distinctVars.length)) = true := by
      refine List.any_eq_true.mpr ⟨p, List.mem_range.mpr hp, ?_⟩
      have hslot_eq : ((st.drop (p * n)).take n).take φ.distinctVars.length = b_max := by
        have hdrop : (st.drop (p * n)).length ≥ n := by
          rw [List.length_drop, show st.length = eStateLen n S from List.length_ofFn]
          have hmul := Nat.mul_le_mul_right n (show p + 1 ≤ expS S from hp)
          rw [Nat.succ_mul] at hmul; simp only [eStateLen_eq]; omega
        have hst_sub : (st.drop (p * n)).take n =
            List.ofFn fun i : Fin n => readBit Z (eInOff δ₀ a n + p * n + i.1) :=
          List.ext_getElem (by
            rw [List.length_take, List.length_ofFn, Nat.min_eq_left]
            simpa only [List.length_drop] using hdrop)
            fun _ _ _ => by simp [List.getElem_take, List.getElem_drop, st, add_assoc]
        rw [hst_sub, ← min_eq_right hv_le]
        change (List.ofFn fun i : Fin n => readBit Z (eInOff δ₀ a n + p * n + i.1)).take
          (min n φ.distinctVars.length) = _
        rw [hslot, min_eq_right hv_le, List.take_of_length_le hb_len.le]
      rw [hslot_eq]; obtain ⟨σ, hφσ, hbits⟩ := (mem_SAT_assignPrefix_iff φ b_max).mp hbsat
      refine (CNF.eval_congr fun u hu => ?_).trans hφσ
      have hidx := List.idxOf_lt_length_iff.mpr (CNF.mem_distinctVars.mpr hu)
      have hidx_bm : List.idxOf u φ.distinctVars < min φ.distinctVars.length b_max.length := by
        rw [hb_len, min_self]; exact hidx
      rw [List.getD_eq_getElem _ _ (hb_len.symm ▸ hidx), ← hbits _ hidx_bm, List.getElem_idxOf]
    simp only [hok, decide_true, Bool.true_and]
  rw [Cslib.Quantum.acceptProb, Circuit.run, show expBfsGates δ₀ n S K =
    eRoundsUpTo δ₀ a n ++ eFinStage δ₀ a from rfl,
    Circuit.ofCodes_append, Quantum.Circuit.eval_append,
    Circuit.measureProb_eval_ofCodes (eFinStage_cl δ₀ a), ← sum_filter, ← measureProb]
  exact hpow_ge.trans (hn_prob.trans (measureProb_mono _ (S := univ.filter (eInv δ₀ a φ b_max n))
    fun Z hZ => mem_filter.mpr ⟨mem_univ _, hfin_of_inv Z (mem_filter.mp hZ).2⟩))

theorem expBfs_reject (δ₀ : ℝ) (x : List Bool) {n S K : ℕ} (hn_eq : x.length = n)
    (hx_nmem : x ∉ encCNF '' SAT) :
    acceptProb (expBfsWidth δ₀ n S K) (expBfsGates δ₀ n S K) x ≤ 1 / 3 := by
  classical
  let a : ExpParam := ((n, S), K); set N := expBfsWidth δ₀ n S K
  have hrounds_bounds : ∀ g ∈ eRoundsUpTo δ₀ a n, n ≤ g.target ∧ g.target < eFinOff δ₀ a := by
    intro g hg; obtain ⟨k, hk, hgk⟩ := List.mem_flatMap.mp hg
    have hlt_n := List.mem_range.mp hk; have hwf := eRound_wf δ₀ a k hlt_n g hgk
    have h2 : eOutOff δ₀ a k + eStateLen n S ≤ eFinOff δ₀ a := by
      rw [eOutOff_eq]
      have : eInOff δ₀ a (k + 1) ≤ eInOff δ₀ a n := by simp only [eInOff_eq]; gcongr; exact hlt_n
      dsimp [a] at *; simp only [eFinOff_eq] at *; omega
    exact ⟨(by dsimp [a]; simp only [eRBase_eq, eInOff_eq]; omega : n ≤ eRBase δ₀ a k).trans
      hwf.2.1, hwf.2.2.trans_le h2⟩
  have hrounds_supp : ∀ Z : Fin N → Bool, (∃ i < n, readBit Z i ≠ x.getD i false) ∨
      (∃ q, eFinOff δ₀ a ≤ q ∧ readBit Z q = true) →
      (Circuit.eval (Circuit.ofCodes N (eRoundsUpTo δ₀ a n)) (ket (inputState N x))).ofLp Z =
        0 := by
    intro Z hbad; rcases hbad with ⟨i, hi, hne⟩ | ⟨q, hq_ge, hqt⟩
    · have hN : x.length ≤ N ∧ i < N := by
        dsimp [N]; simp only [expBfsWidth_eq, eResBit_eq, eFinOff_eq, eInOff_eq]; omega
      have hne' : Z ⟨i, hN.2⟩ ≠ (inputState N x) ⟨i, hN.2⟩ := by
        rw [← readBit_fin Z ⟨i, hN.2⟩, ← readBit_fin (inputState N x) ⟨i, hN.2⟩]
        simpa [readBit_inputState hN.1 i] using hne
      exact eval_ofCodes_ket_eq_zero_of_target_ne
        (fun g hg => by have := (hrounds_bounds g hg).1; dsimp only; omega) hne'
    · have hqN : q < N := by
        by_contra hnot; rw [readBit_of_le Z (Nat.le_of_not_lt hnot)] at hqt; cases hqt
      refine eval_ofCodes_eq_zero_of_target_lt (k := eFinOff δ₀ a)
        (fun g hg => (hrounds_bounds g hg).2) (ket (inputState N x)) (fun Y ⟨j, hj, hYt⟩ => ?_)
        ⟨⟨q, hqN⟩, hq_ge, (readBit_fin Z ⟨q, hqN⟩).symm.trans hqt⟩
      have hX_j : inputState N x j = false := (readBit_fin (inputState N x) j).symm.trans
        (readBit_inputState_of_le (by
          dsimp [a] at hj; simp only [eFinOff_eq, eInOff_eq] at hj; omega))
      simp [ket_apply, show Y ≠ inputState N x from fun h => by rw [h, hX_j] at hYt; cases hYt]
  rw [Cslib.Quantum.acceptProb, Circuit.run, show expBfsGates δ₀ n S K =
    eRoundsUpTo δ₀ a n ++ eFinStage δ₀ a from rfl,
    Circuit.ofCodes_append, Quantum.Circuit.eval_append,
    Circuit.measureProb_eval_ofCodes (eFinStage_cl δ₀ a)]
  have hzero_amp : ∀ Z ∈ univ.filter (fun Z : Fin N → Bool =>
      classicalRun (eFinStage δ₀ a) Z ∈ accepting N), ‖(Circuit.eval (Circuit.ofCodes N
        (eRoundsUpTo δ₀ a n)) (ket (inputState N x))).ofLp Z‖ ^ 2 = 0 := by
    intro Z hZ
    have hbad : (∃ i < n, readBit Z i ≠ x.getD i false) ∨
        (∃ q, eFinOff δ₀ a ≤ q ∧ readBit Z q = true) := by
      by_contra hgood; push Not at hgood
      have hfin := (eFinEval_prob δ₀ a x hn_eq Z hgood.1
        (fun q hq => Bool.eq_false_iff.mpr (hgood.2 q hq))).mp (mem_filter.mp hZ).2
      rw [expFinFn_eq] at hfin
      rw [List.take_append_of_le_length hn_eq.ge, List.take_of_length_le hn_eq.le,
        List.drop_append_of_le_length hn_eq.ge, List.drop_of_length_le hn_eq.le,
        List.nil_append] at hfin
      have hdec_and := Bool.and_eq_true_iff.mp (by simpa using hfin :
        decide (encCNF (cnfDecoder.decode x) = x) && ((List.range (expS S)).any fun p =>
          evalDistinctVars (cnfDecoder.decode x) ((((List.ofFn fun i : Fin (eStateLen n S) =>
            readBit Z (eInOff δ₀ a n + i.1)).drop (p * n)).take n).take
              (cnfDecoder.decode x).distinctVars.length)) = true)
      obtain ⟨p, _, hp_eval⟩ := List.any_eq_true.mp hdec_and.2
      exact hx_nmem ⟨cnfDecoder.decode x, ⟨_, hp_eval⟩, of_decide_eq_true hdec_and.1⟩
    rw [hrounds_supp Z hbad, norm_zero, sq, mul_zero]
  rw [Finset.sum_eq_zero fun Z _ => by
    split_ifs with hacc <;> [exact hzero_amp Z (mem_filter.mpr ⟨mem_univ _, hacc⟩); rfl]]; norm_num


end ExpBFSRun

end Papers.arxiv_2510_01953
