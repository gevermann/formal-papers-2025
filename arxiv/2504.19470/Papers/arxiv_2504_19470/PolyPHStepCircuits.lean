module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
public import Papers.arxiv_2504_19470.Defs
public import Papers.arxiv_2504_19470.OracleConfigEncoding

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime

/-!
# Uniform Step Circuits for `OracleTimeMachine` Simulation (Lemma 3.2 Helper)

This helper module constructs the three uniform polynomial-time Boolean circuit families
(`C_init`, `C_qry`, `C_nxt`) computing the initial configuration, oracle query + unary length, and
next configuration of an `OracleTimeMachine` for **Lemma 3.2** of Agarwal and Kundu
(`arXiv:2504.19470`).

## Main definitions

* `Papers.arxiv_2504_19470.polyPHQueryVec`: extracts the fixed-width `(q, ulen)` vector.
* `Papers.arxiv_2504_19470.polyPHNextCfgVec`: computes the next fixed-width configuration.

## Main results

* `Papers.arxiv_2504_19470.exists_polyPHStepCircuits`: uniform polynomial-time circuits for
  initialization, query extraction, and transition steps.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-- Extract fixed-width `(q, ulen)` of length `2 * s + 1` from a configuration `cfg`. -/
@[expose] def polyPHQueryVec (V : OracleTimeMachine) (s : ℕ) (z cfg : List Bool) : List Bool :=
  if isRunningCfg s cfg then
    match V.step (z, decodeRunningMem cfg) with
    | .query q₀ _ _ =>
      if q₀.length ≤ s then
        q₀ ++ List.replicate (s - q₀.length) false ++
          (List.range (s + 1)).map fun k => decide (k = q₀.length)
      else List.replicate (2 * s + 1) false
    | _ => List.replicate (2 * s + 1) false
  else List.replicate (2 * s + 1) false

/-- Compute the next fixed-width configuration of `V` given oracle answer `ans`. -/
@[expose] def polyPHNextCfgVec (V : OracleTimeMachine) (s : ℕ) (z cfg : List Bool)
    (ans : Bool) : List Bool :=
  if isRunningCfg s cfg then
    match V.step (z, decodeRunningMem cfg) with
    | .halt a => haltCfg s a
    | .next m' => cfgOfMem s m'
    | .query _ m0 m1 => cfgOfMem s (if ans then m1 else m0)
  else cfg

theorem polyPHQueryVec_eq (V : OracleTimeMachine) (s : ℕ) (z cfg : List Bool) :
    polyPHQueryVec V s z cfg =
      (if isRunningCfg s cfg then
        match V.step (z, decodeRunningMem cfg) with
        | .query q₀ _ _ =>
          if q₀.length ≤ s then
            q₀ ++ List.replicate (s - q₀.length) false ++
              (List.range (s + 1)).map fun k => decide (k = q₀.length)
          else List.replicate (2 * s + 1) false
        | _ => List.replicate (2 * s + 1) false
      else List.replicate (2 * s + 1) false) := rfl

theorem polyPHNextCfgVec_eq (V : OracleTimeMachine) (s : ℕ) (z cfg : List Bool) (ans : Bool) :
    polyPHNextCfgVec V s z cfg ans =
      (if isRunningCfg s cfg then
        match V.step (z, decodeRunningMem cfg) with
        | .halt a => haltCfg s a
        | .next m' => cfgOfMem s m'
        | .query _ m0 m1 => cfgOfMem s (if ans then m1 else m0)
      else cfg) := rfl

private theorem idxOf_oneHot {m j : ℕ} (hj : j < m) :
    ((List.range m).map fun k => decide (k = j)).idxOf true = j := by
  have hmem : true ∈ (List.range m).map (fun k => decide (k = j)) :=
    List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by simp⟩
  have hlt : ((List.range m).map fun k => decide (k = j)).idxOf true < m := by
    have := List.idxOf_lt_length_of_mem hmem; simpa using this
  have hget := List.getElem_idxOf (by simpa using hlt :
    ((List.range m).map fun k => decide (k = j)).idxOf true < _)
  simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq] at hget
  exact hget

private theorem exists_recover_pt (f : ℕ → ℕ)
    (hf_pt : ComputableInPolyTime f encUnary encUnary)
    (hf_mono : ∀ {a b}, a ≤ b → f a ≤ f b) :
    ∃ recFn : ℕ → ℕ, ComputableInPolyTime recFn encUnary encUnary ∧
      ∀ n, recFn (n + f n) = n := by
  let recFn (L : ℕ) : ℕ := ((List.range (L + 1)).find? fun k => decide (k + f k = L)).getD 0
  refine ⟨recFn, ?_, fun n => ?_⟩
  · unfold recFn
    have htest : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.2 + f q.2 = q.1))
        (encPair encUnary encUnary) encBool := by
      have hf2 : ComputableInPolyTime (fun q : ℕ × ℕ => f q.2)
          (encPair encUnary encUnary) encUnary :=
        hf_pt.comp (ComputableInPolyTime.snd encUnary encUnary)
      fun_prop
    have hfind := ComputableInPolyTime.findWith htest ComputableInPolyTime.id'
      (by fun_prop : ComputableInPolyTime (fun L : ℕ => List.range (L + 1))
        encUnary (encList encUnary))
    exact ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const 0)
  · have huniq (k : ℕ) (hk : k + f k = n + f n) : k = n := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hf_mono h.le; omega
      · have := hf_mono h.le; omega
    have hsome : ((List.range (n + f n + 1)).find? fun k =>
        decide (k + f k = n + f n)).isSome :=
      List.find?_isSome.mpr ⟨n, List.mem_range.mpr (by omega), by simp⟩
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
    have hfk := List.find?_some (p := fun k => decide (k + f k = n + f n)) hk
    simp [recFn, hk, huniq k (decide_eq_true_eq.mp hfk)]

private theorem computableInPolyTime_isRunningCfg {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → ℕ} {cfg : γ → List Bool}
    (hs : ComputableInPolyTime s encIn encUnary)
    (hcfg : ComputableInPolyTime cfg encIn encBits) :
    ComputableInPolyTime (fun x => isRunningCfg (s x) (cfg x)) encIn encBool := by
  simp only [isRunningCfg_eq]
  have hlen : ComputableInPolyTime (fun x => (cfg x).length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp hcfg
  have hs3 : ComputableInPolyTime (fun x => s x + 3) encIn encUnary :=
    ComputableInPolyTime.unary_add.comp (hs.prod (ComputableInPolyTime.const 3))
  have hs1 : ComputableInPolyTime (fun x => s x + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add.comp (hs.prod (ComputableInPolyTime.const 1))
  have hdrop : ComputableInPolyTime (fun x => (cfg x).drop 2) encIn encBits :=
    ComputableInPolyTime.bitsDropWithInput hcfg (ComputableInPolyTime.const 2)
  have hidx : ComputableInPolyTime (fun x => ((cfg x).drop 2).idxOf true) encIn encUnary :=
    ComputableInPolyTime.idxOfWithInput
      ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp hdrop)
      (ComputableInPolyTime.const true)
  have hc1 : ComputableInPolyTime (fun x => decide ((cfg x).length = s x + 3)) encIn encBool :=
    hlen.decide_eq' hs3
  have hc2 : ComputableInPolyTime (fun x => !(cfg x).getD 0 false) encIn encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsGetDWithInput hcfg (ComputableInPolyTime.const 0) false)
  have hc3 : ComputableInPolyTime (fun x => !(cfg x).getD 1 false) encIn encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsGetDWithInput hcfg (ComputableInPolyTime.const 1) false)
  have hc4 : ComputableInPolyTime
      (fun x => decide (((cfg x).drop 2).idxOf true < s x + 1)) encIn encBool :=
    ComputableInPolyTime.unary_lt.comp (hidx.prod hs1)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).prod hc3)).prod hc4)

private theorem computableInPolyTime_decodeRunningMem {γ : Type} {encIn : γ ↪ List Bool}
    {cfg : γ → List Bool} (hcfg : ComputableInPolyTime cfg encIn encBits) :
    ComputableInPolyTime (fun x => decodeRunningMem (cfg x)) encIn encBits := by
  simp only [decodeRunningMem_eq]
  have hdrop : ComputableInPolyTime (fun x => (cfg x).drop 2) encIn encBits := by fun_prop
  have hidx : ComputableInPolyTime (fun x => ((cfg x).drop 2).idxOf true) encIn encUnary :=
    ComputableInPolyTime.idxOfWithInput
      ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp hdrop)
      (ComputableInPolyTime.const true)
  fun_prop

/-- Uniform polynomial-time Boolean circuit families for initialization, query extraction, and
single-step state transition of an `OracleTimeMachine`. -/
theorem exists_polyPHStepCircuits (V : OracleTimeMachine) (i : ℕ) (p : Polynomial ℕ)
    (c d : ℕ) :
    let mLen (n : ℕ) : ℕ := n + n ^ i * p.eval n
    let S (n : ℕ) : ℕ := c * (mLen n + 1) ^ d
    let Wcfg (n : ℕ) : ℕ := S n + 3
    (∃ C_init : (k : ℕ) → Circuit signature k 1,
      ComputableInPolyTime (fun k => (C_init k).code) encUnary encCode ∧
      ∀ (n : ℕ) (z : List Bool) (j : ℕ), z.length = mLen n → j < Wcfg n →
        evalOutput (z ++ (List.range (Wcfg n)).map fun k => decide (k = j))
          (C_init (mLen n + Wcfg n)).code.1 ((C_init (mLen n + Wcfg n)).code.2.getD 0 0) =
          (cfgOfMem (S n) (V.initMem z)).getD j false) ∧
    (∃ C_qry : (k : ℕ) → Circuit signature k 1,
      ComputableInPolyTime (fun k => (C_qry k).code) encUnary encCode ∧
      ∀ (n : ℕ) (z cfg : List Bool) (j : ℕ),
        z.length = mLen n → cfg.length = Wcfg n → j < 2 * S n + 1 →
        evalOutput (z ++ cfg ++ (List.range (2 * S n + 1)).map fun k => decide (k = j))
          (C_qry (mLen n + Wcfg n + (2 * S n + 1))).code.1
          ((C_qry (mLen n + Wcfg n + (2 * S n + 1))).code.2.getD 0 0) =
          (polyPHQueryVec V (S n) z cfg).getD j false) ∧
    (∃ C_nxt : (k : ℕ) → Circuit signature k 1,
      ComputableInPolyTime (fun k => (C_nxt k).code) encUnary encCode ∧
      ∀ (n : ℕ) (z cfg : List Bool) (ans : Bool) (j : ℕ),
        z.length = mLen n → cfg.length = Wcfg n → j < Wcfg n →
        evalOutput (z ++ cfg ++ [ans] ++ (List.range (Wcfg n)).map fun k => decide (k = j))
          (C_nxt (mLen n + Wcfg n + 1 + Wcfg n)).code.1
          ((C_nxt (mLen n + Wcfg n + 1 + Wcfg n)).code.2.getD 0 0) =
          (polyPHNextCfgVec V (S n) z cfg ans).getD j false) := by
  intro mLen S Wcfg
  have hp_mono : ∀ {a b}, a ≤ b → p.eval a ≤ p.eval b := fun {a b} hab => by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab j)
  have hm_mono : ∀ {a b}, a ≤ b → mLen a ≤ mLen b := fun {a b} hab =>
    Nat.add_le_add hab (Nat.mul_le_mul (Nat.pow_le_pow_left hab i) (hp_mono hab))
  have hS_mono : ∀ {a b}, a ≤ b → S a ≤ S b := fun hab =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hm_mono hab) 1) d)
  have hp_pt : ComputableInPolyTime (fun n => p.eval n) encUnary encUnary :=
    ComputableInPolyTime.unary_eval p
  have hmLen_pt : ComputableInPolyTime mLen encUnary encUnary := by unfold mLen; fun_prop
  have hS_pt : ComputableInPolyTime S encUnary encUnary := by unfold S; fun_prop
  have hWcfg_pt : ComputableInPolyTime Wcfg encUnary encUnary := by unfold Wcfg; fun_prop
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `C_init`
    obtain ⟨rec1, hrec1_pt, hrec1_spec⟩ := exists_recover_pt (fun n => n ^ i * p.eval n + Wcfg n)
      (by fun_prop) (fun {a b} hab => by
        have := Nat.mul_le_mul (Nat.pow_le_pow_left hab i) (hp_mono hab)
        have := hS_mono hab; dsimp only [Wcfg]; omega)
    let initBitFn (raw : List Bool) : Bool :=
      let n := rec1 raw.length
      (cfgOfMem (S n) (V.initMem (raw.take (mLen n)))).getD ((raw.drop (mLen n)).idxOf true) false
    have hinitBit_pt : ComputableInPolyTime initBitFn encBits encBool := by
      unfold initBitFn
      dsimp only
      have hn : ComputableInPolyTime (fun raw : List Bool => rec1 raw.length) encBits encUnary :=
        hrec1_pt.comp ComputableInPolyTime.length_bits
      have hm : ComputableInPolyTime (fun raw : List Bool => mLen (rec1 raw.length))
          encBits encUnary := hmLen_pt.comp hn
      have hs : ComputableInPolyTime (fun raw : List Bool => S (rec1 raw.length))
          encBits encUnary := hS_pt.comp hn
      have hz : ComputableInPolyTime (fun raw : List Bool => raw.take (mLen (rec1 raw.length)))
          encBits encBits := by fun_prop
      have hdrop : ComputableInPolyTime (fun raw : List Bool => raw.drop (mLen (rec1 raw.length)))
          encBits encBits := by fun_prop
      have hj : ComputableInPolyTime
          (fun raw : List Bool => (raw.drop (mLen (rec1 raw.length))).idxOf true)
          encBits encUnary :=
        ComputableInPolyTime.idxOfWithInput
          ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp hdrop)
          (ComputableInPolyTime.const true)
      have hcfg : ComputableInPolyTime
          (fun raw : List Bool => cfgOfMem (S (rec1 raw.length))
            (V.initMem (raw.take (mLen (rec1 raw.length))))) encBits encBits :=
        computableInPolyTime_cfgOfMem hs (V.computableInPolyTime_initMem.comp hz)
      fun_prop
    obtain ⟨C_init, hC_pt, hC_eval⟩ := CircuitValue.exists_uniformCircuits hinitBit_pt
    refine ⟨C_init, hC_pt, fun n z j hz hj => ?_⟩
    let raw := z ++ (List.range (Wcfg n)).map fun k => decide (k = j)
    have hraw_len : raw.length = mLen n + Wcfg n := by simp [raw, hz]
    have hev := hC_eval raw
    change (C_init raw.length).eval interpretation (fun i : Fin raw.length => raw[i]) 0 =
      initBitFn raw at hev
    rw [Circuit.eval_eq_evalOutput,
      show (List.ofFn fun i : Fin raw.length => raw[i]) = raw from
        List.ext_getElem (by simp) fun _ _ _ => by simp] at hev
    have hout : ((C_init raw.length).outputs 0).toNat = (C_init raw.length).code.2.getD 0 0 := by
      simp [Circuit.code, List.getD_eq_getElem?_getD]
    rw [hout] at hev
    have hce : evalOutput raw (C_init (mLen n + Wcfg n)).code.1
        ((C_init (mLen n + Wcfg n)).code.2.getD 0 0) = initBitFn raw := by
      rw [← hraw_len]; exact hev
    rw [hce]
    have hrec : rec1 raw.length = n := by
      rw [hraw_len, show mLen n + Wcfg n = n + (n ^ i * p.eval n + Wcfg n) by
        dsimp only [mLen]; omega]
      exact hrec1_spec n
    have htk : raw.take (mLen n) = z := by simp [raw, hz]
    have hidx : (raw.drop (mLen n)).idxOf true = j := by
      rw [show raw.drop (mLen n) = (List.range (Wcfg n)).map fun k => decide (k = j) by
        simp [raw, hz]]
      exact idxOf_oneHot hj
    simp only [initBitFn, hrec, htk, hidx]
  · -- 2. `C_qry`
    obtain ⟨rec2, hrec2_pt, hrec2_spec⟩ := exists_recover_pt
      (fun n => n ^ i * p.eval n + Wcfg n + (2 * S n + 1)) (by fun_prop) (fun {a b} hab => by
        have := Nat.mul_le_mul (Nat.pow_le_pow_left hab i) (hp_mono hab)
        have := hS_mono hab; dsimp only [Wcfg]; omega)
    let queryBitFn (raw : List Bool) : Bool :=
      let n := rec2 raw.length
      let z := raw.take (mLen n)
      let cfg := (raw.drop (mLen n)).take (Wcfg n)
      let j := (raw.drop (mLen n + Wcfg n)).idxOf true
      (polyPHQueryVec V (S n) z cfg).getD j false
    have hqueryBit_pt : ComputableInPolyTime queryBitFn encBits encBool := by
      have hn : ComputableInPolyTime (fun raw : List Bool => rec2 raw.length) encBits encUnary :=
        hrec2_pt.comp ComputableInPolyTime.length_bits
      have hm : ComputableInPolyTime (fun raw : List Bool => mLen (rec2 raw.length))
          encBits encUnary := hmLen_pt.comp hn
      have hs : ComputableInPolyTime (fun raw : List Bool => S (rec2 raw.length))
          encBits encUnary := hS_pt.comp hn
      have hw : ComputableInPolyTime (fun raw : List Bool => Wcfg (rec2 raw.length))
          encBits encUnary := hWcfg_pt.comp hn
      have hz : ComputableInPolyTime (fun raw : List Bool => raw.take (mLen (rec2 raw.length)))
          encBits encBits := by fun_prop
      have hcfg : ComputableInPolyTime
          (fun raw : List Bool => (raw.drop (mLen (rec2 raw.length))).take (Wcfg (rec2 raw.length)))
          encBits encBits := by fun_prop
      have hdrop : ComputableInPolyTime
          (fun raw : List Bool => raw.drop (mLen (rec2 raw.length) + Wcfg (rec2 raw.length)))
          encBits encBits := by fun_prop
      have hj : ComputableInPolyTime
          (fun raw : List Bool =>
            (raw.drop (mLen (rec2 raw.length) + Wcfg (rec2 raw.length))).idxOf true)
          encBits encUnary :=
        ComputableInPolyTime.idxOfWithInput
          ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp hdrop)
          (ComputableInPolyTime.const true)
      have hisRun : ComputableInPolyTime
          (fun raw : List Bool =>
            isRunningCfg (S (rec2 raw.length))
              ((raw.drop (mLen (rec2 raw.length))).take (Wcfg (rec2 raw.length))))
          encBits encBool := computableInPolyTime_isRunningCfg hs hcfg
      have hdecMem : ComputableInPolyTime
          (fun raw : List Bool =>
            decodeRunningMem ((raw.drop (mLen (rec2 raw.length))).take (Wcfg (rec2 raw.length))))
          encBits encBits := computableInPolyTime_decodeRunningMem hcfg
      let encQ := encPair encBits (encPair encBits encBits)
      let encRest := encSum encQ encBool
      have hact : ComputableInPolyTime
          (fun raw : List Bool =>
            match V.step (raw.take (mLen (rec2 raw.length)),
              decodeRunningMem ((raw.drop (mLen (rec2 raw.length))).take (Wcfg (rec2 raw.length))))
            with
            | .next m => Sum.inl m
            | .query q0 m0 m1 => Sum.inr (Sum.inl (q0, m0, m1))
            | .halt a => Sum.inr (Sum.inr a))
          encBits (encSum encBits encRest) :=
        (V.computableInPolyTime_step.comp (hz.prod hdecMem)).of_enc_eq fun raw => by
          dsimp only [Function.comp_def]
          cases V.step (raw.take (mLen (rec2 raw.length)),
            decodeRunningMem
              ((raw.drop (mLen (rec2 raw.length))).take (Wcfg (rec2 raw.length)))) <;>
            rfl
      have hzeros : ComputableInPolyTime
          (fun raw : List Bool => List.replicate (2 * S (rec2 raw.length) + 1) false)
          encBits encBits := by fun_prop
      have hqb : ComputableInPolyTime
          (fun r : List Bool × (List Bool × List Bool × List Bool) =>
            let s := S (rec2 r.1.length)
            if r.2.1.length ≤ s then
              r.2.1 ++ List.replicate (s - r.2.1.length) false ++
                (List.range (s + 1)).map fun k => decide (k = r.2.1.length)
            else List.replicate (2 * s + 1) false)
          (encPair encBits encQ) encBits := by
        let encR := encPair encBits encQ
        have hr1 := ComputableInPolyTime.fst encBits encQ
        have hr2 := ComputableInPolyTime.snd encBits encQ
        have hq0 : ComputableInPolyTime
            (fun r : List Bool × (List Bool × List Bool × List Bool) => r.2.1) encR encBits :=
          (ComputableInPolyTime.fst encBits (encPair encBits encBits)).comp hr2
        have hs1 : ComputableInPolyTime
            (fun r : List Bool × (List Bool × List Bool × List Bool) => S (rec2 r.1.length))
            encR encUnary := hs.comp hr1
        have hcond : ComputableInPolyTime
            (fun r : List Bool × (List Bool × List Bool × List Bool) =>
              decide (r.2.1.length ≤ S (rec2 r.1.length))) encR encBool := by fun_prop
        have hoh : ComputableInPolyTime
            (fun r : List Bool × (List Bool × List Bool × List Bool) =>
              (List.range (S (rec2 r.1.length) + 1)).map fun k => decide (k = r.2.1.length))
            encR encBits :=
          (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
            (ComputableInPolyTime.mapWith
              (by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 = p.1))
                (encPair encUnary encUnary) encBool)
              (ComputableInPolyTime.length_bits.comp hq0)
              (by fun_prop : ComputableInPolyTime
                (fun r : List Bool × (List Bool × List Bool × List Bool) =>
                  List.range (S (rec2 r.1.length) + 1)) encR (encList encUnary)))
        have hpos : ComputableInPolyTime
            (fun r : List Bool × (List Bool × List Bool × List Bool) =>
              r.2.1 ++ List.replicate (S (rec2 r.1.length) - r.2.1.length) false ++
                (List.range (S (rec2 r.1.length) + 1)).map fun k => decide (k = r.2.1.length))
            encR encBits := by
          have hpad : ComputableInPolyTime
              (fun r : List Bool × (List Bool × List Bool × List Bool) =>
                List.replicate (S (rec2 r.1.length) - r.2.1.length) false)
              encR encBits := by
            have := ComputableInPolyTime.length_bits.comp hq0; fun_prop
          exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hq0 hpad) hoh
        exact (hcond.ite' hpos (hzeros.comp hr1)).of_enc_eq fun r => by
          by_cases hc : r.2.1.length ≤ S (rec2 r.1.length) <;> simp [hc]
      let qF (raw : List Bool) (q : List Bool × List Bool × List Bool) : List Bool :=
        let s := S (rec2 raw.length)
        if q.1.length ≤ s then
          q.1 ++ List.replicate (s - q.1.length) false ++
            (List.range (s + 1)).map fun k => decide (k = q.1.length)
        else List.replicate (2 * s + 1) false
      let zF (raw : List Bool) (_ : Bool) : List Bool :=
        List.replicate (2 * S (rec2 raw.length) + 1) false
      let nF (raw : List Bool) (_ : List Bool) : List Bool :=
        List.replicate (2 * S (rec2 raw.length) + 1) false
      have hrest_elim := ComputableInPolyTime.sumElimSnd (left := qF) (right := zF)
        hqb (hzeros.comp (ComputableInPolyTime.fst encBits encBool))
      have helim := (ComputableInPolyTime.sumElimSnd (left := nF)
        (right := fun raw (s : (List Bool × List Bool × List Bool) ⊕ Bool) =>
          s.elim (qF raw) (zF raw))
        (hzeros.comp (ComputableInPolyTime.fst encBits encBits)) hrest_elim).comp
        (ComputableInPolyTime.id'.prod hact)
      have hqv : ComputableInPolyTime
          (fun raw : List Bool =>
            polyPHQueryVec V (S (rec2 raw.length)) (raw.take (mLen (rec2 raw.length)))
              ((raw.drop (mLen (rec2 raw.length))).take (Wcfg (rec2 raw.length))))
          encBits encBits :=
        (hisRun.ite' helim hzeros).of_enc_eq fun raw => by
          dsimp only [Function.comp_def, polyPHQueryVec, qF, zF, nF]
          by_cases hr : isRunningCfg (S (rec2 raw.length))
              ((raw.drop (mLen (rec2 raw.length))).take (Wcfg (rec2 raw.length))) = true
          · simp only [hr, ↓reduceIte]
            cases V.step _ <;> rfl
          · simp [hr]
      unfold queryBitFn; dsimp only; fun_prop
    obtain ⟨C_qry, hC_pt, hC_eval⟩ := CircuitValue.exists_uniformCircuits hqueryBit_pt
    refine ⟨C_qry, hC_pt, fun n z cfg j hz hcfg hj => ?_⟩
    let raw := z ++ cfg ++ (List.range (2 * S n + 1)).map fun k => decide (k = j)
    have hraw_len : raw.length = mLen n + Wcfg n + (2 * S n + 1) := by
      simp [raw, hz, hcfg]; omega
    have hev := hC_eval raw
    change (C_qry raw.length).eval interpretation (fun i : Fin raw.length => raw[i]) 0 =
      queryBitFn raw at hev
    rw [Circuit.eval_eq_evalOutput,
      show (List.ofFn fun i : Fin raw.length => raw[i]) = raw from
        List.ext_getElem (by simp) fun _ _ _ => by simp] at hev
    have hout : ((C_qry raw.length).outputs 0).toNat = (C_qry raw.length).code.2.getD 0 0 := by
      simp [Circuit.code, List.getD_eq_getElem?_getD]
    rw [hout] at hev
    have hce : evalOutput raw (C_qry (mLen n + Wcfg n + (2 * S n + 1))).code.1
        ((C_qry (mLen n + Wcfg n + (2 * S n + 1))).code.2.getD 0 0) = queryBitFn raw := by
      rw [← hraw_len]; exact hev
    rw [hce]
    have hrec : rec2 raw.length = n := by
      rw [hraw_len, show mLen n + Wcfg n + (2 * S n + 1) =
        n + (n ^ i * p.eval n + Wcfg n + (2 * S n + 1)) by dsimp only [mLen]; omega]
      exact hrec2_spec n
    have htk : raw.take (mLen n) = z := by
      dsimp only [raw]
      rw [List.append_assoc, List.take_append_of_le_length hz.ge, List.take_of_length_le hz.le]
    have hcfg' : (raw.drop (mLen n)).take (Wcfg n) = cfg := by
      dsimp only [raw]
      rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le hz.le, List.nil_append, hz,
        Nat.sub_self, List.drop_zero, List.take_append_of_le_length hcfg.ge,
        List.take_of_length_le hcfg.le]
    have hidx : (raw.drop (mLen n + Wcfg n)).idxOf true = j := by
      have hlen12 : (z ++ cfg).length = mLen n + Wcfg n := by simp [hz, hcfg]
      rw [show raw.drop (mLen n + Wcfg n) =
        (List.range (2 * S n + 1)).map fun k => decide (k = j) by
          dsimp only [raw]
          rw [List.drop_append, List.drop_eq_nil_of_le hlen12.le, List.nil_append, hlen12,
            Nat.sub_self, List.drop_zero]]
      exact idxOf_oneHot hj
    simp only [queryBitFn, hrec, htk, hcfg', hidx]
  · -- 3. `C_nxt`
    obtain ⟨rec3, hrec3_pt, hrec3_spec⟩ := exists_recover_pt
      (fun n => n ^ i * p.eval n + Wcfg n + 1 + Wcfg n) (by fun_prop) (fun {a b} hab => by
        have := Nat.mul_le_mul (Nat.pow_le_pow_left hab i) (hp_mono hab)
        have := hS_mono hab; dsimp only [Wcfg]; omega)
    let nextBitFn (raw : List Bool) : Bool :=
      let n := rec3 raw.length
      let z := raw.take (mLen n)
      let cfg := (raw.drop (mLen n)).take (Wcfg n)
      let ans := raw.getD (mLen n + Wcfg n) false
      let j := (raw.drop (mLen n + Wcfg n + 1)).idxOf true
      (polyPHNextCfgVec V (S n) z cfg ans).getD j false
    have hnextBit_pt : ComputableInPolyTime nextBitFn encBits encBool := by
      have hn : ComputableInPolyTime (fun raw : List Bool => rec3 raw.length) encBits encUnary :=
        hrec3_pt.comp ComputableInPolyTime.length_bits
      have hm : ComputableInPolyTime (fun raw : List Bool => mLen (rec3 raw.length))
          encBits encUnary := hmLen_pt.comp hn
      have hs : ComputableInPolyTime (fun raw : List Bool => S (rec3 raw.length))
          encBits encUnary := hS_pt.comp hn
      have hw : ComputableInPolyTime (fun raw : List Bool => Wcfg (rec3 raw.length))
          encBits encUnary := hWcfg_pt.comp hn
      have hz : ComputableInPolyTime (fun raw : List Bool => raw.take (mLen (rec3 raw.length)))
          encBits encBits := by fun_prop
      have hcfg : ComputableInPolyTime
          (fun raw : List Bool => (raw.drop (mLen (rec3 raw.length))).take (Wcfg (rec3 raw.length)))
          encBits encBits := by fun_prop
      have hans : ComputableInPolyTime
          (fun raw : List Bool => raw.getD (mLen (rec3 raw.length) + Wcfg (rec3 raw.length)) false)
          encBits encBool := by fun_prop
      have hdrop : ComputableInPolyTime
          (fun raw : List Bool => raw.drop (mLen (rec3 raw.length) + Wcfg (rec3 raw.length) + 1))
          encBits encBits := by fun_prop
      have hj : ComputableInPolyTime
          (fun raw : List Bool =>
            (raw.drop (mLen (rec3 raw.length) + Wcfg (rec3 raw.length) + 1)).idxOf true)
          encBits encUnary :=
        ComputableInPolyTime.idxOfWithInput
          ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp hdrop)
          (ComputableInPolyTime.const true)
      have hisRun : ComputableInPolyTime
          (fun raw : List Bool =>
            isRunningCfg (S (rec3 raw.length))
              ((raw.drop (mLen (rec3 raw.length))).take (Wcfg (rec3 raw.length))))
          encBits encBool := computableInPolyTime_isRunningCfg hs hcfg
      have hdecMem : ComputableInPolyTime
          (fun raw : List Bool =>
            decodeRunningMem ((raw.drop (mLen (rec3 raw.length))).take (Wcfg (rec3 raw.length))))
          encBits encBits := computableInPolyTime_decodeRunningMem hcfg
      let encQ := encPair encBits (encPair encBits encBits)
      let encRest := encSum encQ encBool
      have hact : ComputableInPolyTime
          (fun raw : List Bool =>
            match V.step (raw.take (mLen (rec3 raw.length)),
              decodeRunningMem ((raw.drop (mLen (rec3 raw.length))).take (Wcfg (rec3 raw.length))))
            with
            | .next m => Sum.inl m
            | .query q0 m0 m1 => Sum.inr (Sum.inl (q0, m0, m1))
            | .halt a => Sum.inr (Sum.inr a))
          encBits (encSum encBits encRest) :=
        (V.computableInPolyTime_step.comp (hz.prod hdecMem)).of_enc_eq fun raw => by
          dsimp only [Function.comp_def]
          cases V.step (raw.take (mLen (rec3 raw.length)),
            decodeRunningMem
              ((raw.drop (mLen (rec3 raw.length))).take (Wcfg (rec3 raw.length)))) <;>
            rfl
      have hnb : ComputableInPolyTime
          (fun r : List Bool × List Bool => cfgOfMem (S (rec3 r.1.length)) r.2)
          (encPair encBits encBits) encBits :=
        computableInPolyTime_cfgOfMem (hs.comp (ComputableInPolyTime.fst encBits encBits))
          (ComputableInPolyTime.snd encBits encBits)
      have hqb : ComputableInPolyTime
          (fun r : List Bool × (List Bool × List Bool × List Bool) =>
            cfgOfMem (S (rec3 r.1.length))
              (if r.1.getD (mLen (rec3 r.1.length) + Wcfg (rec3 r.1.length)) false
               then r.2.2.2 else r.2.2.1))
          (encPair encBits encQ) encBits := by
        have hr1 := ComputableInPolyTime.fst encBits encQ
        have hr2 := ComputableInPolyTime.snd encBits encQ
        have hm0 := (ComputableInPolyTime.fst encBits encBits).comp
          ((ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp hr2)
        have hm1 := (ComputableInPolyTime.snd encBits encBits).comp
          ((ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp hr2)
        exact computableInPolyTime_cfgOfMem (hs.comp hr1) ((hans.comp hr1).ite' hm1 hm0)
      have hhb : ComputableInPolyTime
          (fun r : List Bool × Bool => haltCfg (S (rec3 r.1.length)) r.2)
          (encPair encBits encBool) encBits := by
        have hs1 : ComputableInPolyTime (fun r : List Bool × Bool => S (rec3 r.1.length))
            (encPair encBits encBool) encUnary :=
          hs.comp (ComputableInPolyTime.fst encBits encBool)
        simp only [haltCfg_eq]
        exact ComputableInPolyTime.bitsAppend
          ((Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp (by fun_prop))
          (by fun_prop : ComputableInPolyTime (fun r : List Bool × Bool =>
            List.replicate (S (rec3 r.1.length) + 1) false) (encPair encBits encBool) encBits)
      let nF (raw : List Bool) (m : List Bool) : List Bool := cfgOfMem (S (rec3 raw.length)) m
      let qF (raw : List Bool) (q : List Bool × List Bool × List Bool) : List Bool :=
        cfgOfMem (S (rec3 raw.length))
          (if raw.getD (mLen (rec3 raw.length) + Wcfg (rec3 raw.length)) false
           then q.2.2 else q.2.1)
      let hF (raw : List Bool) (a : Bool) : List Bool := haltCfg (S (rec3 raw.length)) a
      have hrest_elim := ComputableInPolyTime.sumElimSnd (left := qF) (right := hF) hqb hhb
      have helim := (ComputableInPolyTime.sumElimSnd (left := nF)
        (right := fun raw (s : (List Bool × List Bool × List Bool) ⊕ Bool) =>
          s.elim (qF raw) (hF raw)) hnb hrest_elim).comp
        (ComputableInPolyTime.id'.prod hact)
      have hnv : ComputableInPolyTime
          (fun raw : List Bool =>
            polyPHNextCfgVec V (S (rec3 raw.length)) (raw.take (mLen (rec3 raw.length)))
              ((raw.drop (mLen (rec3 raw.length))).take (Wcfg (rec3 raw.length)))
              (raw.getD (mLen (rec3 raw.length) + Wcfg (rec3 raw.length)) false))
          encBits encBits :=
        (hisRun.ite' helim hcfg).of_enc_eq fun raw => by
          dsimp only [Function.comp_def, polyPHNextCfgVec, nF, qF, hF]
          by_cases hr : isRunningCfg (S (rec3 raw.length))
              ((raw.drop (mLen (rec3 raw.length))).take (Wcfg (rec3 raw.length))) = true
          · simp only [hr, ↓reduceIte]
            cases V.step _ <;> rfl
          · simp [hr]
      unfold nextBitFn; dsimp only; fun_prop
    obtain ⟨C_nxt, hC_pt, hC_eval⟩ := CircuitValue.exists_uniformCircuits hnextBit_pt
    refine ⟨C_nxt, hC_pt, fun n z cfg ans j hz hcfg hj => ?_⟩
    let raw := z ++ cfg ++ [ans] ++ (List.range (Wcfg n)).map fun k => decide (k = j)
    have hraw_len : raw.length = mLen n + Wcfg n + 1 + Wcfg n := by
      simp [raw, hz, hcfg]; omega
    have hev := hC_eval raw
    change (C_nxt raw.length).eval interpretation (fun i : Fin raw.length => raw[i]) 0 =
      nextBitFn raw at hev
    rw [Circuit.eval_eq_evalOutput,
      show (List.ofFn fun i : Fin raw.length => raw[i]) = raw from
        List.ext_getElem (by simp) fun _ _ _ => by simp] at hev
    have hout : ((C_nxt raw.length).outputs 0).toNat = (C_nxt raw.length).code.2.getD 0 0 := by
      simp [Circuit.code, List.getD_eq_getElem?_getD]
    rw [hout] at hev
    have hce : evalOutput raw (C_nxt (mLen n + Wcfg n + 1 + Wcfg n)).code.1
        ((C_nxt (mLen n + Wcfg n + 1 + Wcfg n)).code.2.getD 0 0) = nextBitFn raw := by
      rw [← hraw_len]; exact hev
    rw [hce]
    have hrec : rec3 raw.length = n := by
      rw [hraw_len, show mLen n + Wcfg n + 1 + Wcfg n =
        n + (n ^ i * p.eval n + Wcfg n + 1 + Wcfg n) by dsimp only [mLen]; omega]
      exact hrec3_spec n
    have htk : raw.take (mLen n) = z := by
      dsimp only [raw]
      rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length hz.ge,
        List.take_of_length_le hz.le]
    have hcfg' : (raw.drop (mLen n)).take (Wcfg n) = cfg := by
      dsimp only [raw]
      rw [List.append_assoc, List.append_assoc, List.drop_append, List.drop_eq_nil_of_le hz.le,
        List.nil_append, hz, Nat.sub_self, List.drop_zero, List.take_append_of_le_length hcfg.ge,
        List.take_of_length_le hcfg.le]
    have hans' : raw.getD (mLen n + Wcfg n) false = ans := by
      rw [show raw = (z ++ cfg) ++ (ans :: (List.range (Wcfg n)).map fun k => decide (k = j)) by
            simp [raw, List.append_assoc],
        List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hz, hcfg])]
      simp [hz, hcfg]
    have hidx : (raw.drop (mLen n + Wcfg n + 1)).idxOf true = j := by
      have hlen123 : (z ++ cfg ++ [ans]).length = mLen n + Wcfg n + 1 := by simp [hz, hcfg]; omega
      rw [show raw.drop (mLen n + Wcfg n + 1) =
        (List.range (Wcfg n)).map fun k => decide (k = j) by
          dsimp only [raw]
          rw [List.drop_append, List.drop_eq_nil_of_le hlen123.le, List.nil_append, hlen123,
            Nat.sub_self, List.drop_zero]]
      exact idxOf_oneHot hj
    simp only [nextBitFn, hrec, htk, hcfg', hans', hidx]

end Papers.arxiv_2504_19470
