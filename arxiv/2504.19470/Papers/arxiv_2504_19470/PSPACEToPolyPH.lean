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

public import Papers.arxiv_2504_19470.Defs

import CslibFrontier.Algorithms.Reachability.Savitch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2504_19470.ClassicalPathMachine
import Papers.arxiv_2504_19470.OracleConfigEncoding

/-!
# Inclusion `PromisePSPACE^O ⊆ PromisePolyPH^O` (Lemma 3.2, Part 1)

This module proves the first inclusion of **Lemma 3.2** of Agarwal and Kundu, *Non-Standard Oracles
for Bounded-Error Complexity Classes* (`arXiv:2504.19470`): for every classical oracle `O`,
`PromisePSPACEWithOracle O ⊆ PromisePolyPHWithOracle O` via a 2-step Savitch alternating verifier.

## Main results

* `Papers.arxiv_2504_19470.PromisePSPACEWithOracle_subset_PromisePolyPHWithOracle`:
  `PromisePSPACE^O ⊆ PromisePolyPH^O`.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Complexity Cslib.Reachability Turing.MultiTapeTM

/-! ### Part 1: `PromisePSPACEWithOracle O ⊆ PromisePolyPHWithOracle O` -/

private theorem alternation_const (q : Bool) (ns : List ℕ) (P : Prop) :
    Alternation q ns (fun _ => P) ↔ P := by
  induction ns generalizing q with
  | nil => rfl
  | cons m ms ih =>
    cases q
    · simp only [Alternation, ih]
      exact ⟨fun h => h (List.replicate m false) List.length_replicate, fun h _ _ => h⟩
    · simp only [Alternation, ih]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨List.replicate m false, List.length_replicate, h⟩⟩

private theorem alternation_append (q : Bool) (ns₁ ns₂ : List ℕ) (P : List Bool → Prop) :
    Alternation q (ns₁ ++ ns₂) P ↔
      Alternation q ns₁ (fun w₁ =>
        Alternation (if ns₁.length % 2 = 0 then q else !q) ns₂ (fun w₂ => P (w₁ ++ w₂))) := by
  induction ns₁ generalizing q P with
  | nil => simp [Alternation]
  | cons m ms ih =>
    have hpar : ∀ b : Bool, (if (m :: ms).length % 2 = 0 then b else !b) =
        (if ms.length % 2 = 0 then !b else b) := by
      intro b
      simp only [List.length_cons]
      cases hm : ms.length % 2 with
      | zero => simp [Nat.add_mod, hm]
      | succ r =>
        have : r = 0 := by omega
        subst this; simp [Nat.add_mod, hm]
    cases q
    · simp only [List.cons_append, Alternation]
      refine forall_congr' fun w => imp_congr_right fun _ => ?_
      rw [ih true]
      have hp : (if ms.length % 2 = 0 then true else !true) =
          (if (m :: ms).length % 2 = 0 then false else !false) := by
        have := hpar false; simp only [Bool.not_false] at this ⊢; exact this.symm
      rw [hp]
      simp only [List.append_assoc]
    · simp only [List.cons_append, Alternation]
      refine exists_congr fun w => and_congr_right fun _ => ?_
      rw [ih false]
      have hp : (if ms.length % 2 = 0 then false else !false) =
          (if (m :: ms).length % 2 = 0 then true else !true) := by
        have := hpar true; simp only [Bool.not_true] at this ⊢; exact this.symm
      rw [hp]
      simp only [List.append_assoc]

private def savitchFold (w : ℕ) (u₀ v₀ : List Bool) (wbits : List Bool) (rounds : ℕ) :
    List Bool × List Bool :=
  (List.range rounds).foldl
    (fun (st : List Bool × List Bool) (r : ℕ) =>
      let m := (wbits.drop (2 * r * w)).take w
      let dir := wbits.getD ((2 * r + 1) * w) false
      if dir then (m, st.2) else (st.1, m))
    (u₀, v₀)

private theorem computableInPolyTime_savitchFold {γ : Type} {encIn : γ ↪ List Bool}
    {w rounds : γ → ℕ} {u₀ v₀ wbits : γ → List Bool} {B : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hr : ComputableInPolyTime rounds encIn encUnary)
    (hu : ComputableInPolyTime u₀ encIn encBits)
    (hv : ComputableInPolyTime v₀ encIn encBits)
    (hwb : ComputableInPolyTime wbits encIn encBits)
    (hB : ComputableInPolyTime B encIn encUnary)
    (hwB : ∀ x, w x ≤ B x) (huB : ∀ x, (u₀ x).length ≤ B x) (hvB : ∀ x, (v₀ x).length ≤ B x) :
    ComputableInPolyTime (fun x => savitchFold (w x) (u₀ x) (v₀ x) (wbits x) (rounds x))
      encIn (encPair encBits encBits) := by
  unfold savitchFold
  let encPar := encPair encUnary encBits
  have hpar : ComputableInPolyTime (fun x => (w x, wbits x)) encIn encPar := hw.prod hwb
  let stepFn (par : ℕ × List Bool) (st : List Bool × List Bool) (r : ℕ) : List Bool × List Bool :=
    let m := (par.2.drop (2 * r * par.1)).take par.1
    let dir := par.2.getD ((2 * r + 1) * par.1) false
    if dir then (m, st.2) else (st.1, m)
  have hstep_fold : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) × ℕ => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encPar (encPair encBits encBits)) encUnary)
      (encPair encBits encBits) := by
    let encF := encPair (encPair encPar (encPair encBits encBits)) encUnary
    have hf1 := ComputableInPolyTime.fst (encPair encPar (encPair encBits encBits)) encUnary
    have hq2 : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) × ℕ => q.2) encF encUnary :=
      ComputableInPolyTime.snd (encPair encPar (encPair encBits encBits)) encUnary
    have hw0 : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) × ℕ => q.1.1.1) encF encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hf1)
    have hwb0 : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) × ℕ => q.1.1.2) encF encBits :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hf1)
    have hst1 : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) × ℕ => q.1.2.1) encF encBits :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hf1)
    have hst2 : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) × ℕ => q.1.2.2) encF encBits :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hf1)
    have hm0 : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) × ℕ =>
          (q.1.1.2.drop (2 * q.2 * q.1.1.1)).take q.1.1.1) encF encBits := by fun_prop
    have hdir : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) × ℕ =>
          q.1.1.2.getD ((2 * q.2 + 1) * q.1.1.1) false) encF encBool := by fun_prop
    exact hdir.ite' (hm0.prod hst2) (hst1.prod hm0)
  have hB3 : ComputableInPolyTime (fun x => 3 * (B x + 4)) encIn encUnary := by fun_prop
  refine ComputableInPolyTime.foldlWith (step := stepFn) hpar
    (by fun_prop : ComputableInPolyTime (fun x => List.range (rounds x)) encIn (encList encUnary))
    (hu.prod hv) hstep_fold (B := fun x => 3 * (B x + 4)) hB3.polyBounded ?_
  intro x k _
  have hinv : ∀ (l : List ℕ) (st : List Bool × List Bool),
      st.1.length ≤ B x → st.2.length ≤ B x →
      let res := l.foldl (stepFn (w x, wbits x)) st
      res.1.length ≤ B x ∧ res.2.length ≤ B x := by
    intro l
    induction l with
    | nil => intro st h1 h2; exact ⟨h1, h2⟩
    | cons r rs ih =>
      intro st h1 h2
      have hwx := hwB x
      refine ih _ ?_ ?_ <;>
        (dsimp only [stepFn]; split_ifs <;> simp [List.length_take] <;> omega)
  have hres := hinv ((List.range (rounds x)).take k) (u₀ x, v₀ x) (huB x) (hvB x)
  simp only [length_encPair, encBits, Function.Embedding.refl_apply]
  omega

private theorem savitchFold_succ (w : ℕ) (u₀ v₀ : List Bool) (m d : List Bool) (rest : List Bool)
    (hm : m.length = w) (hd : d.length = w) (hw : 0 < w) (r : ℕ) :
    savitchFold w u₀ v₀ (m ++ d ++ rest) (r + 1) =
      savitchFold w (if d.getD 0 false then m else u₀)
        (if d.getD 0 false then v₀ else m) rest r := by
  have hstep0 :
      ((m ++ d ++ rest).drop 0).take w = m ∧ (m ++ d ++ rest).getD w false = d.getD 0 false := by
    refine ⟨?_, ?_⟩
    · rw [List.drop_zero, List.append_assoc, List.take_append_of_le_length hm.ge,
        List.take_of_length_le hm.le]
    · rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right hm.le, hm, Nat.sub_self,
        List.getElem?_append_left (by omega : 0 < d.length)]
  have hshift (j : ℕ) :
      ((m ++ d ++ rest).drop (2 * (j + 1) * w)).take w = (rest.drop (2 * j * w)).take w ∧
      (m ++ d ++ rest).getD ((2 * (j + 1) + 1) * w) false = rest.getD ((2 * j + 1) * w) false := by
    have hlen : (m ++ d).length = 2 * w := by simp [hm, hd]; omega
    have hge1 : (m ++ d).length ≤ 2 * (j + 1) * w := by
      rw [hlen, show 2 * (j + 1) * w = 2 * j * w + 2 * w by ring]; omega
    have hge2 : (m ++ d).length ≤ (2 * (j + 1) + 1) * w := by
      rw [hlen, show (2 * (j + 1) + 1) * w = (2 * j + 1) * w + 2 * w by ring]; omega
    refine ⟨?_, ?_⟩
    · rw [List.drop_append, List.drop_eq_nil_of_le hge1, List.nil_append, hlen,
        show 2 * (j + 1) * w - 2 * w = 2 * j * w by
          rw [show 2 * (j + 1) * w = 2 * j * w + 2 * w by ring, Nat.add_sub_cancel]]
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right hge2, hlen,
        show (2 * (j + 1) + 1) * w - 2 * w = (2 * j + 1) * w by
          rw [show (2 * (j + 1) + 1) * w = (2 * j + 1) * w + 2 * w by ring, Nat.add_sub_cancel]]
  unfold savitchFold
  rw [List.range_succ_eq_map, List.foldl_cons, Nat.mul_zero, Nat.zero_mul, Nat.zero_add,
    Nat.one_mul, hstep0.1, hstep0.2, List.foldl_map]
  have hst : (if d.getD 0 false then (m, v₀) else (u₀, m)) =
      (if d.getD 0 false then m else u₀, if d.getD 0 false then v₀ else m) := by
    cases d.getD 0 false <;> rfl
  rw [hst]
  refine List.foldl_ext _ _ _ fun st j _ => ?_
  rw [(hshift j).1, (hshift j).2]

private theorem savitch_alternation_iff (w : ℕ) (hw : 0 < w)
    (e : List Bool → List Bool → Bool) (r : ℕ) (u v : List Bool)
    (hu : u.length = w) (hv : v.length = w) :
    Alternation true (List.replicate (2 * r) w)
        (fun wbits =>
          let uv := savitchFold w u v wbits r
          reach e w 0 uv.1 uv.2 = true) ↔
      reach e w r u v = true := by
  induction r generalizing u v with
  | zero => simp [savitchFold]
  | succ r ih =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
    conv_rhs => unfold reach
    simp only [Alternation, List.any_eq_true, Bool.and_eq_true, Cslib.BitString.mem_enumList]
    have heqv : ∀ q ns (P Q : List Bool → Prop), (∀ z, P z ↔ Q z) →
        (Alternation q ns P ↔ Alternation q ns Q) := fun q ns => by
      induction ns generalizing q with
      | nil => intro P Q h; exact h []
      | cons _ _ ih' =>
        intro P Q h; cases q
        · exact forall_congr' fun a => imp_congr_right fun _ => ih' _ _ _ fun b => h _
        · exact exists_congr fun a => and_congr_right fun _ => ih' _ _ _ fun b => h _
    constructor
    · rintro ⟨m, hm, hall⟩
      refine ⟨m, hm, ?_, ?_⟩
      · have h0 := hall (List.replicate w false) List.length_replicate
        have hget0 : (List.replicate w false).getD 0 false = false := by
          simp [List.getD_eq_getElem?_getD, hw]
        have hrew : Alternation true (List.replicate (2 * r) w) (fun rest =>
            let uv := savitchFold w u m rest r; reach e w 0 uv.1 uv.2 = true) :=
          (heqv true _ _ _ fun rest => by
            rw [← List.append_assoc, savitchFold_succ w u v m _ rest hm List.length_replicate hw,
              hget0]
            simp).mp h0
        exact (ih u m hu hm).mp hrew
      · have h1 := hall (List.replicate w true) List.length_replicate
        have hget1 : (List.replicate w true).getD 0 false = true := by
          simp [List.getD_eq_getElem?_getD, hw]
        have hrew : Alternation true (List.replicate (2 * r) w) (fun rest =>
            let uv := savitchFold w m v rest r; reach e w 0 uv.1 uv.2 = true) :=
          (heqv true _ _ _ fun rest => by
            rw [← List.append_assoc, savitchFold_succ w u v m _ rest hm List.length_replicate hw,
              hget1]
            simp).mp h1
        exact (ih m v hm hv).mp hrew
    · rintro ⟨m, hm, h1, h2⟩
      refine ⟨m, hm, fun d hd => ?_⟩
      refine (heqv true _ _ _ fun rest => by
        rw [← List.append_assoc, savitchFold_succ w u v m d rest hm hd hw]).mpr ?_
      cases hdir : d.getD 0 false
      · simpa [hdir] using (ih u m hu hm).mpr h1
      · simpa [hdir] using (ih m v hm hv).mpr h2

private def recoverLen (i : ℕ) (p : Polynomial ℕ) (L : ℕ) : ℕ :=
  ((List.range (L + 1)).find? fun k => decide (k + k ^ i * p.eval k = L)).getD 0

private theorem recoverLen_spec {i : ℕ} {p : Polynomial ℕ}
    (hp_mono : ∀ {a b}, a ≤ b → p.eval a ≤ p.eval b) (n : ℕ) :
    recoverLen i p (n + n ^ i * p.eval n) = n := by
  let L := n + n ^ i * p.eval n
  have huniq : ∀ k, k + k ^ i * p.eval k = L → k = n := by
    intro k hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : k ^ i ≤ n ^ i := Nat.pow_le_pow_left hlt.le i
      have h2 : p.eval k ≤ p.eval n := hp_mono hlt.le
      have h3 : k ^ i * p.eval k ≤ n ^ i * p.eval n := Nat.mul_le_mul h1 h2
      omega
    · have h1 : n ^ i ≤ k ^ i := Nat.pow_le_pow_left hgt.le i
      have h2 : p.eval n ≤ p.eval k := hp_mono hgt.le
      have h3 : n ^ i * p.eval n ≤ k ^ i * p.eval k := Nat.mul_le_mul h1 h2
      omega
  have hmem : n ∈ List.range (L + 1) := List.mem_range.mpr (by dsimp only [L]; omega)
  have hsome : ((List.range (L + 1)).find? fun k => decide (k + k ^ i * p.eval k = L)).isSome :=
    List.find?_isSome.mpr ⟨n, hmem, by simp [L]⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
  have hfk := List.find?_some (p := fun k => decide (k + k ^ i * p.eval k = L)) hk
  have hkeq : k = n := huniq k (decide_eq_true_eq.mp hfk)
  simp [recoverLen, L, hk, hkeq]

private theorem computableInPolyTime_isRunningCfg' {γ : Type} {encIn : γ ↪ List Bool}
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

private theorem computableInPolyTime_decodeRunningMem' {γ : Type} {encIn : γ ↪ List Bool}
    {cfg : γ → List Bool} (hcfg : ComputableInPolyTime cfg encIn encBits) :
    ComputableInPolyTime (fun x => decodeRunningMem (cfg x)) encIn encBits := by
  simp only [decodeRunningMem_eq]
  have hdrop : ComputableInPolyTime (fun x => (cfg x).drop 2) encIn encBits := by fun_prop
  have hidx : ComputableInPolyTime (fun x => ((cfg x).drop 2).idxOf true) encIn encUnary :=
    ComputableInPolyTime.idxOfWithInput
      ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp hdrop)
      (ComputableInPolyTime.const true)
  fun_prop

/-- **Lemma 3.2 (direction 1)**: `PromisePSPACEWithOracle O ⊆ PromisePolyPHWithOracle O` for every
classical oracle `O`. -/
theorem PromisePSPACEWithOracle_subset_PromisePolyPHWithOracle (O : ClassicalOracle) :
    PromisePSPACEWithOracle O ⊆ PromisePolyPHWithOracle O := by
  rintro L ⟨M, hyes, hno⟩
  obtain ⟨P, hP⟩ := M.polySpace
  let c : ℕ := P.eval 1 + 1
  let d : ℕ := P.natDegree
  let S : ℕ → ℕ := fun n => c * (n + 1) ^ d
  have hMS : ∀ n, M.space n ≤ S n := fun n => by
    refine (hP n).trans ?_
    have hp : P.eval n ≤ P.eval 1 * (n + 1) ^ P.natDegree := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_range] at hj; simp only [one_pow, mul_one]
      exact Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (Nat.le_succ n) j).trans
          (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)))
    exact hp.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  -- Choose `i ≥ 1` so `2 * (S n + 1) ≤ n ^ i` for all `n ≥ 2`.
  let k0 : ℕ := 2 * (c + 2) + d + 2
  let i : ℕ := d + k0
  have hi_pos : 1 ≤ i := by omega
  have h2S_le (n : ℕ) (hn : 2 ≤ n) : 2 * (S n + 1) ≤ n ^ i := by
    have h2pow : ∀ m : ℕ, m < 2 ^ m := fun m => Nat.lt_two_pow_self
    have h1 : 2 * (S n + 1) ≤ 2 * (c + 1) * (2 * n) ^ d := by
      have hn1 : n + 1 ≤ 2 * n := by omega
      have hpow : (n + 1) ^ d ≤ (2 * n) ^ d := Nat.pow_le_pow_left hn1 d
      have hpos : 1 ≤ (2 * n) ^ d := Nat.one_le_pow _ _ (by omega)
      dsimp only [S]
      nlinarith
    have h2 : 2 * (c + 1) * 2 ^ d ≤ 2 ^ k0 := by
      have hlt := h2pow (2 * (c + 2))
      have hmul : 2 * (c + 1) * 2 ^ d ≤ 2 ^ (2 * (c + 2)) * 2 ^ d :=
        Nat.mul_le_mul_right _ (by omega)
      rw [← pow_add] at hmul
      exact hmul.trans (Nat.pow_le_pow_right (by omega) (by dsimp only [k0]; omega))
    calc 2 * (S n + 1)
        ≤ 2 * (c + 1) * (2 * n) ^ d := h1
      _ = (2 * (c + 1) * 2 ^ d) * n ^ d := by rw [mul_pow]; ring
      _ ≤ 2 ^ k0 * n ^ d := Nat.mul_le_mul_right _ h2
      _ ≤ n ^ k0 * n ^ d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn k0)
      _ = n ^ i := by rw [← pow_add]; congr 1; omega
  let p : Polynomial ℕ := Polynomial.C c * (Polynomial.X + Polynomial.C 1) ^ d + Polynomial.C 3
  have hp_eval (n : ℕ) : p.eval n = S n + 3 := by simp [p, S]
  have hp_mono : ∀ {a b}, a ≤ b → p.eval a ≤ p.eval b := fun {a b} hab => by
    rw [hp_eval, hp_eval]; dsimp only [S]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)) 3
  -- Hardcode the 3 small inputs `[]`, `[false]`, `[true]`.
  let bNil : Bool := (M.run O []).getD false
  let bF : Bool := (M.run O [false]).getD false
  let bT : Bool := (M.run O [true]).getD false
  -- Build the 2-step `OracleTimeMachine`.
  let vStep (qm : List Bool × List Bool) : OracleSpaceAction :=
    let z := qm.1
    let mem := qm.2
    if !mem.isEmpty then .halt (mem.headD false)
    else
      let n := recoverLen i p z.length
      if n == 0 then .halt bNil
      else if n == 1 then .halt (if z.getD 0 false then bT else bF)
      else
        let x := z.take n
        let wbits := z.drop n
        let s := S n
        let w := s + 3
        let uv := savitchFold w (cfgOfMem s (M.initMem x)) (haltCfg s true) wbits (s + 1)
        if uv.1 == uv.2 then .halt true
        else if isRunningCfg s uv.1 then
          let uMem := decodeRunningMem uv.1
          match M.step (x, uMem) with
          | .halt a => .halt (decide (uv.2 = haltCfg s a))
          | .next m' => .halt (decide (m'.length ≤ s ∧ uv.2 = cfgOfMem s m'))
          | .query q₀ m0 m1 =>
            if q₀.length ≤ s ∧ q₀.length ≤ z.length ∧ m0.length ≤ s ∧ m1.length ≤ s then
              .query q₀ [decide (uv.2 = cfgOfMem s m0)] [decide (uv.2 = cfgOfMem s m1)]
            else .halt false
        else .halt false
  have hvStep_pt : ComputableInPolyTime vStep (encPair encBits encBits) encOracleSpaceAction := by
    let encIn := encPair encBits encBits
    have hz := ComputableInPolyTime.fst encBits encBits
    have hmem := ComputableInPolyTime.snd encBits encBits
    have hne : ComputableInPolyTime (fun qm : List Bool × List Bool => !qm.2.isEmpty)
        encIn encBool := by fun_prop
    have hret : ComputableInPolyTime
        (fun qm : List Bool × List Bool => OracleSpaceAction.halt (qm.2.headD false))
        encIn encOracleSpaceAction :=
      computableInPolyTime_oracleSpaceAction_halt
        ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hmem)
    have hrec : ComputableInPolyTime (fun qm : List Bool × List Bool => recoverLen i p qm.1.length)
        encIn encUnary := by
      unfold recoverLen
      have htest : ComputableInPolyTime
          (fun q : ℕ × ℕ => decide (q.2 + q.2 ^ i * p.eval q.2 = q.1))
          (encPair encUnary encUnary) encBool := by
        have hpe : ComputableInPolyTime (fun k : ℕ => p.eval k) encUnary encUnary :=
          ComputableInPolyTime.unary_eval p
        have h2 : ComputableInPolyTime (fun q : ℕ × ℕ => p.eval q.2)
            (encPair encUnary encUnary) encUnary :=
          hpe.comp (ComputableInPolyTime.snd encUnary encUnary)
        fun_prop
      have hfind := ComputableInPolyTime.findWith htest
        (ComputableInPolyTime.length_bits.comp hz)
        (by fun_prop : ComputableInPolyTime (fun qm : List Bool × List Bool =>
          List.range (qm.1.length + 1)) encIn (encList encUnary))
      exact (ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const 0))
    have hx_pt : ComputableInPolyTime
        (fun qm : List Bool × List Bool => qm.1.take (recoverLen i p qm.1.length))
        encIn encBits := by fun_prop
    have hwb_pt : ComputableInPolyTime
        (fun qm : List Bool × List Bool => qm.1.drop (recoverLen i p qm.1.length))
        encIn encBits := by fun_prop
    have hs_pt : ComputableInPolyTime
        (fun qm : List Bool × List Bool => S (recoverLen i p qm.1.length)) encIn encUnary := by
      unfold S; fun_prop
    have hw_pt : ComputableInPolyTime
        (fun qm : List Bool × List Bool => S (recoverLen i p qm.1.length) + 3) encIn encUnary := by
      fun_prop
    have hinit_u : ComputableInPolyTime
        (fun qm : List Bool × List Bool =>
          cfgOfMem (S (recoverLen i p qm.1.length))
            (M.initMem (qm.1.take (recoverLen i p qm.1.length)))) encIn encBits := by
      have hm := M.computableInPolyTime_initMem.comp hx_pt
      exact computableInPolyTime_cfgOfMem hs_pt hm
    have hinit_v : ComputableInPolyTime
        (fun qm : List Bool × List Bool => haltCfg (S (recoverLen i p qm.1.length)) true)
        encIn encBits := by
      simp only [haltCfg_eq]
      exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true, true])
        (by fun_prop : ComputableInPolyTime (fun qm : List Bool × List Bool =>
          List.replicate (S (recoverLen i p qm.1.length) + 1) false) encIn encBits)
    have huv_pt : ComputableInPolyTime
        (fun qm : List Bool × List Bool =>
          savitchFold (S (recoverLen i p qm.1.length) + 3)
            (cfgOfMem (S (recoverLen i p qm.1.length))
              (M.initMem (qm.1.take (recoverLen i p qm.1.length))))
            (haltCfg (S (recoverLen i p qm.1.length)) true)
            (qm.1.drop (recoverLen i p qm.1.length))
            (S (recoverLen i p qm.1.length) + 1))
        encIn (encPair encBits encBits) := by
      have hm := M.computableInPolyTime_initMem.comp hx_pt
      have hB_pt : ComputableInPolyTime
          (fun qm : List Bool × List Bool =>
            S (recoverLen i p qm.1.length) + 3 +
              (M.initMem (qm.1.take (recoverLen i p qm.1.length))).length)
          encIn encUnary := by fun_prop
      exact computableInPolyTime_savitchFold hw_pt (by fun_prop) hinit_u hinit_v hwb_pt hB_pt
        (fun _ => by omega) (fun _ => by simp [cfgOfMem_eq]; omega)
        (fun _ => by simp [haltCfg_eq])
    have hu_pt : ComputableInPolyTime
        (fun qm : List Bool × List Bool =>
          (savitchFold (S (recoverLen i p qm.1.length) + 3)
            (cfgOfMem (S (recoverLen i p qm.1.length))
              (M.initMem (qm.1.take (recoverLen i p qm.1.length))))
            (haltCfg (S (recoverLen i p qm.1.length)) true)
            (qm.1.drop (recoverLen i p qm.1.length))
            (S (recoverLen i p qm.1.length) + 1)).1)
        encIn encBits :=
      (ComputableInPolyTime.fst encBits encBits).comp huv_pt
    have hv_pt : ComputableInPolyTime
        (fun qm : List Bool × List Bool =>
          (savitchFold (S (recoverLen i p qm.1.length) + 3)
            (cfgOfMem (S (recoverLen i p qm.1.length))
              (M.initMem (qm.1.take (recoverLen i p qm.1.length))))
            (haltCfg (S (recoverLen i p qm.1.length)) true)
            (qm.1.drop (recoverLen i p qm.1.length))
            (S (recoverLen i p qm.1.length) + 1)).2)
        encIn encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp huv_pt
    have hisRun : ComputableInPolyTime
        (fun qm : List Bool × List Bool =>
          isRunningCfg (S (recoverLen i p qm.1.length))
            (savitchFold (S (recoverLen i p qm.1.length) + 3)
              (cfgOfMem (S (recoverLen i p qm.1.length))
                (M.initMem (qm.1.take (recoverLen i p qm.1.length))))
              (haltCfg (S (recoverLen i p qm.1.length)) true)
              (qm.1.drop (recoverLen i p qm.1.length))
              (S (recoverLen i p qm.1.length) + 1)).1) encIn encBool :=
      computableInPolyTime_isRunningCfg' hs_pt hu_pt
    have hdecMem : ComputableInPolyTime
        (fun qm : List Bool × List Bool =>
          decodeRunningMem
            (savitchFold (S (recoverLen i p qm.1.length) + 3)
              (cfgOfMem (S (recoverLen i p qm.1.length))
                (M.initMem (qm.1.take (recoverLen i p qm.1.length))))
              (haltCfg (S (recoverLen i p qm.1.length)) true)
              (qm.1.drop (recoverLen i p qm.1.length))
              (S (recoverLen i p qm.1.length) + 1)).1) encIn encBits :=
      computableInPolyTime_decodeRunningMem' hu_pt
    let encQ := encPair encBits (encPair encBits encBits)
    let encRest := encSum encQ encBool
    have hact_sum : ComputableInPolyTime
        (fun qm : List Bool × List Bool =>
          match M.step (qm.1.take (recoverLen i p qm.1.length),
              decodeRunningMem (savitchFold (S (recoverLen i p qm.1.length) + 3)
                (cfgOfMem (S (recoverLen i p qm.1.length))
                  (M.initMem (qm.1.take (recoverLen i p qm.1.length))))
                (haltCfg (S (recoverLen i p qm.1.length)) true)
                (qm.1.drop (recoverLen i p qm.1.length))
                (S (recoverLen i p qm.1.length) + 1)).1) with
          | .next m => Sum.inl m
          | .query q0 m0 m1 => Sum.inr (Sum.inl (q0, m0, m1))
          | .halt a => Sum.inr (Sum.inr a))
        encIn (encSum encBits encRest) :=
      (M.computableInPolyTime_step.comp (hx_pt.prod hdecMem)).of_enc_eq fun qm => by
        dsimp only [Function.comp_def]
        cases M.step (qm.1.take (recoverLen i p qm.1.length),
          decodeRunningMem (savitchFold (S (recoverLen i p qm.1.length) + 3)
            (cfgOfMem (S (recoverLen i p qm.1.length))
              (M.initMem (qm.1.take (recoverLen i p qm.1.length))))
            (haltCfg (S (recoverLen i p qm.1.length)) true)
            (qm.1.drop (recoverLen i p qm.1.length))
            (S (recoverLen i p qm.1.length) + 1)).1) <;> rfl
    have hnext_b : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool =>
          OracleSpaceAction.halt (decide (q.2.length ≤ S (recoverLen i p q.1.1.length) ∧
            (savitchFold (S (recoverLen i p q.1.1.length) + 3)
              (cfgOfMem (S (recoverLen i p q.1.1.length))
                (M.initMem (q.1.1.take (recoverLen i p q.1.1.length))))
              (haltCfg (S (recoverLen i p q.1.1.length)) true)
              (q.1.1.drop (recoverLen i p q.1.1.length))
              (S (recoverLen i p q.1.1.length) + 1)).2 =
            cfgOfMem (S (recoverLen i p q.1.1.length)) q.2)))
        (encPair encIn encBits) encOracleSpaceAction := by
      have h1 := ComputableInPolyTime.fst encIn encBits
      have h2 := ComputableInPolyTime.snd encIn encBits
      have hs1 : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × List Bool => S (recoverLen i p q.1.1.length))
          (encPair encIn encBits) encUnary := hs_pt.comp h1
      have hv1 : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × List Bool =>
            (savitchFold (S (recoverLen i p q.1.1.length) + 3)
              (cfgOfMem (S (recoverLen i p q.1.1.length))
                (M.initMem (q.1.1.take (recoverLen i p q.1.1.length))))
              (haltCfg (S (recoverLen i p q.1.1.length)) true)
              (q.1.1.drop (recoverLen i p q.1.1.length))
              (S (recoverLen i p q.1.1.length) + 1)).2)
          (encPair encIn encBits) encBits := hv_pt.comp h1
      have hcfg : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × List Bool =>
            cfgOfMem (S (recoverLen i p q.1.1.length)) q.2) (encPair encIn encBits) encBits :=
        computableInPolyTime_cfgOfMem hs1 h2
      have hc1 : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × List Bool =>
            decide (q.2.length ≤ S (recoverLen i p q.1.1.length)))
          (encPair encIn encBits) encBool :=
        ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.length_bits.comp h2).prod hs1)
      have hc2 : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × List Bool =>
            decide ((savitchFold (S (recoverLen i p q.1.1.length) + 3)
              (cfgOfMem (S (recoverLen i p q.1.1.length))
                (M.initMem (q.1.1.take (recoverLen i p q.1.1.length))))
              (haltCfg (S (recoverLen i p q.1.1.length)) true)
              (q.1.1.drop (recoverLen i p q.1.1.length))
              (S (recoverLen i p q.1.1.length) + 1)).2 =
              cfgOfMem (S (recoverLen i p q.1.1.length)) q.2))
          (encPair encIn encBits) encBool :=
        hv1.decide_eq' hcfg
      have hb := ComputableInPolyTime.bool_and.comp (hc1.prod hc2)
      exact (computableInPolyTime_oracleSpaceAction_halt hb).of_enc_eq fun q => by
        simp [Bool.decide_and]
    have hquery_b : ComputableInPolyTime
        (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
          let s := S (recoverLen i p r.1.1.length)
          let uv := savitchFold (s + 3)
            (cfgOfMem s (M.initMem (r.1.1.take (recoverLen i p r.1.1.length))))
            (haltCfg s true) (r.1.1.drop (recoverLen i p r.1.1.length)) (s + 1)
          if r.2.1.length ≤ s ∧ r.2.1.length ≤ r.1.1.length ∧ r.2.2.1.length ≤ s ∧
              r.2.2.2.length ≤ s then
            OracleSpaceAction.query r.2.1
              [decide (uv.2 = cfgOfMem s r.2.2.1)] [decide (uv.2 = cfgOfMem s r.2.2.2)]
          else OracleSpaceAction.halt false)
        (encPair encIn encQ) encOracleSpaceAction := by
      let encR := encPair encIn encQ
      have hr1 := ComputableInPolyTime.fst encIn encQ
      have hr2 := ComputableInPolyTime.snd encIn encQ
      have hq0 : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) => r.2.1)
          encR encBits :=
        (ComputableInPolyTime.fst encBits (encPair encBits encBits)).comp hr2
      have hm0 : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) => r.2.2.1)
          encR encBits :=
        (ComputableInPolyTime.fst encBits encBits).comp
          ((ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp hr2)
      have hm1 : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) => r.2.2.2)
          encR encBits :=
        (ComputableInPolyTime.snd encBits encBits).comp
          ((ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp hr2)
      have hs1 : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
            S (recoverLen i p r.1.1.length)) encR encUnary := hs_pt.comp hr1
      have hv1 : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
            (savitchFold (S (recoverLen i p r.1.1.length) + 3)
              (cfgOfMem (S (recoverLen i p r.1.1.length))
                (M.initMem (r.1.1.take (recoverLen i p r.1.1.length))))
              (haltCfg (S (recoverLen i p r.1.1.length)) true)
              (r.1.1.drop (recoverLen i p r.1.1.length))
              (S (recoverLen i p r.1.1.length) + 1)).2) encR encBits := hv_pt.comp hr1
      have hz1 : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) => r.1.1)
          encR encBits := hz.comp hr1
      have hc1 : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
            decide (r.2.1.length ≤ S (recoverLen i p r.1.1.length))) encR encBool :=
        ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.length_bits.comp hq0).prod hs1)
      have hc2 : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
            decide (r.2.1.length ≤ r.1.1.length)) encR encBool :=
        ComputableInPolyTime.unary_le.comp
          ((ComputableInPolyTime.length_bits.comp hq0).prod
            (ComputableInPolyTime.length_bits.comp hz1))
      have hc3 : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
            decide (r.2.2.1.length ≤ S (recoverLen i p r.1.1.length))) encR encBool :=
        ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.length_bits.comp hm0).prod hs1)
      have hc4 : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
            decide (r.2.2.2.length ≤ S (recoverLen i p r.1.1.length))) encR encBool :=
        ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.length_bits.comp hm1).prod hs1)
      have hcond := ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).prod hc3)).prod hc4)
      have hcfg0 := computableInPolyTime_cfgOfMem hs1 hm0
      have hcfg1 := computableInPolyTime_cfgOfMem hs1 hm1
      have heq0 := hv1.decide_eq' hcfg0
      have heq1 := hv1.decide_eq' hcfg1
      have hb0 : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
            [decide ((savitchFold (S (recoverLen i p r.1.1.length) + 3)
              (cfgOfMem (S (recoverLen i p r.1.1.length))
                (M.initMem (r.1.1.take (recoverLen i p r.1.1.length))))
              (haltCfg (S (recoverLen i p r.1.1.length)) true)
              (r.1.1.drop (recoverLen i p r.1.1.length))
              (S (recoverLen i p r.1.1.length) + 1)).2 =
              cfgOfMem (S (recoverLen i p r.1.1.length)) r.2.2.1)]) encR encBits :=
        (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
          ((ComputableInPolyTime.cons encBool).comp (heq0.prod (ComputableInPolyTime.const [])))
      have hb1 : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
            [decide ((savitchFold (S (recoverLen i p r.1.1.length) + 3)
              (cfgOfMem (S (recoverLen i p r.1.1.length))
                (M.initMem (r.1.1.take (recoverLen i p r.1.1.length))))
              (haltCfg (S (recoverLen i p r.1.1.length)) true)
              (r.1.1.drop (recoverLen i p r.1.1.length))
              (S (recoverLen i p r.1.1.length) + 1)).2 =
              cfgOfMem (S (recoverLen i p r.1.1.length)) r.2.2.2)]) encR encBits :=
        (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
          ((ComputableInPolyTime.cons encBool).comp (heq1.prod (ComputableInPolyTime.const [])))
      exact (hcond.ite' (computableInPolyTime_oracleSpaceAction_query hq0 hb0 hb1)
        (computableInPolyTime_oracleSpaceAction_halt (ComputableInPolyTime.const false))).of_enc_eq
        fun r => by
          by_cases hc : r.2.1.length ≤ S (recoverLen i p r.1.1.length) ∧
              r.2.1.length ≤ r.1.1.length ∧
              r.2.2.1.length ≤ S (recoverLen i p r.1.1.length) ∧
              r.2.2.2.length ≤ S (recoverLen i p r.1.1.length)
          · simp [hc]
          · have hcf : (decide (r.2.1.length ≤ S (recoverLen i p r.1.1.length)) &&
                decide (r.2.1.length ≤ r.1.1.length) &&
                decide (r.2.2.1.length ≤ S (recoverLen i p r.1.1.length)) &&
                decide (r.2.2.2.length ≤ S (recoverLen i p r.1.1.length))) = false := by
              rw [Bool.eq_false_iff]; intro ht
              simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
              exact hc ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩
            simp [hc, hcf]
    have hhalt_b : ComputableInPolyTime
        (fun r : (List Bool × List Bool) × Bool =>
          OracleSpaceAction.halt (decide ((savitchFold (S (recoverLen i p r.1.1.length) + 3)
            (cfgOfMem (S (recoverLen i p r.1.1.length))
              (M.initMem (r.1.1.take (recoverLen i p r.1.1.length))))
            (haltCfg (S (recoverLen i p r.1.1.length)) true)
            (r.1.1.drop (recoverLen i p r.1.1.length))
            (S (recoverLen i p r.1.1.length) + 1)).2 =
            haltCfg (S (recoverLen i p r.1.1.length)) r.2)))
        (encPair encIn encBool) encOracleSpaceAction := by
      have h1 := ComputableInPolyTime.fst encIn encBool
      have h2 := ComputableInPolyTime.snd encIn encBool
      have hs1 : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × Bool => S (recoverLen i p r.1.1.length))
          (encPair encIn encBool) encUnary := hs_pt.comp h1
      have hv1 : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × Bool =>
            (savitchFold (S (recoverLen i p r.1.1.length) + 3)
              (cfgOfMem (S (recoverLen i p r.1.1.length))
                (M.initMem (r.1.1.take (recoverLen i p r.1.1.length))))
              (haltCfg (S (recoverLen i p r.1.1.length)) true)
              (r.1.1.drop (recoverLen i p r.1.1.length))
              (S (recoverLen i p r.1.1.length) + 1)).2)
          (encPair encIn encBool) encBits := hv_pt.comp h1
      have hhc : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × Bool =>
            haltCfg (S (recoverLen i p r.1.1.length)) r.2) (encPair encIn encBool) encBits := by
        simp only [haltCfg_eq]
        have hhd : ComputableInPolyTime (fun r : (List Bool × List Bool) × Bool => [true, r.2])
            (encPair encIn encBool) encBits :=
          (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
            ((ComputableInPolyTime.cons encBool).comp
              ((ComputableInPolyTime.const true).prod
                ((ComputableInPolyTime.cons encBool).comp
                  (h2.prod (ComputableInPolyTime.const [])))))
        have hs1p : ComputableInPolyTime
            (fun r : (List Bool × List Bool) × Bool => S (recoverLen i p r.1.1.length) + 1)
            (encPair encIn encBool) encUnary :=
          ComputableInPolyTime.unary_add.comp (hs1.prod (ComputableInPolyTime.const 1))
        have hrep : ComputableInPolyTime
            (fun r : (List Bool × List Bool) × Bool =>
              List.replicate (S (recoverLen i p r.1.1.length) + 1) false)
            (encPair encIn encBool) encBits :=
          (ComputableInPolyTime.bitsReplicate false).comp hs1p
        exact ComputableInPolyTime.bitsAppend hhd hrep
      exact computableInPolyTime_oracleSpaceAction_halt (hv1.decide_eq' hhc)
    let nextF (qm : List Bool × List Bool) (m : List Bool) : OracleSpaceAction :=
      OracleSpaceAction.halt (decide (m.length ≤ S (recoverLen i p qm.1.length) ∧
        (savitchFold (S (recoverLen i p qm.1.length) + 3)
          (cfgOfMem (S (recoverLen i p qm.1.length))
            (M.initMem (qm.1.take (recoverLen i p qm.1.length))))
          (haltCfg (S (recoverLen i p qm.1.length)) true)
          (qm.1.drop (recoverLen i p qm.1.length))
          (S (recoverLen i p qm.1.length) + 1)).2 =
        cfgOfMem (S (recoverLen i p qm.1.length)) m))
    let queryF (qm : List Bool × List Bool) (q : List Bool × List Bool × List Bool) :
        OracleSpaceAction :=
      let s := S (recoverLen i p qm.1.length)
      let uv := savitchFold (s + 3)
        (cfgOfMem s (M.initMem (qm.1.take (recoverLen i p qm.1.length))))
        (haltCfg s true) (qm.1.drop (recoverLen i p qm.1.length)) (s + 1)
      if q.1.length ≤ s ∧ q.1.length ≤ qm.1.length ∧ q.2.1.length ≤ s ∧ q.2.2.length ≤ s then
        OracleSpaceAction.query q.1
          [decide (uv.2 = cfgOfMem s q.2.1)] [decide (uv.2 = cfgOfMem s q.2.2)]
      else OracleSpaceAction.halt false
    let haltF (qm : List Bool × List Bool) (a : Bool) : OracleSpaceAction :=
      OracleSpaceAction.halt (decide ((savitchFold (S (recoverLen i p qm.1.length) + 3)
        (cfgOfMem (S (recoverLen i p qm.1.length))
          (M.initMem (qm.1.take (recoverLen i p qm.1.length))))
        (haltCfg (S (recoverLen i p qm.1.length)) true)
        (qm.1.drop (recoverLen i p qm.1.length))
        (S (recoverLen i p qm.1.length) + 1)).2 =
        haltCfg (S (recoverLen i p qm.1.length)) a))
    have hrest_elim := ComputableInPolyTime.sumElimSnd (left := queryF) (right := haltF)
      hquery_b hhalt_b
    have helim := (ComputableInPolyTime.sumElimSnd (left := nextF)
      (right := fun qm (s : (List Bool × List Bool × List Bool) ⊕ Bool) =>
        s.elim (queryF qm) (haltF qm)) hnext_b hrest_elim).comp
      (ComputableInPolyTime.id'.prod hact_sum)
    have huveq : ComputableInPolyTime
        (fun qm : List Bool × List Bool =>
          (savitchFold (S (recoverLen i p qm.1.length) + 3)
            (cfgOfMem (S (recoverLen i p qm.1.length))
              (M.initMem (qm.1.take (recoverLen i p qm.1.length))))
            (haltCfg (S (recoverLen i p qm.1.length)) true)
            (qm.1.drop (recoverLen i p qm.1.length))
            (S (recoverLen i p qm.1.length) + 1)).1 ==
          (savitchFold (S (recoverLen i p qm.1.length) + 3)
            (cfgOfMem (S (recoverLen i p qm.1.length))
              (M.initMem (qm.1.take (recoverLen i p qm.1.length))))
            (haltCfg (S (recoverLen i p qm.1.length)) true)
            (qm.1.drop (recoverLen i p qm.1.length))
            (S (recoverLen i p qm.1.length) + 1)).2) encIn encBool :=
      hu_pt.beq hv_pt
    have hbig := huveq.ite'
      (computableInPolyTime_oracleSpaceAction_halt (ComputableInPolyTime.const true))
      (hisRun.ite' helim
        (computableInPolyTime_oracleSpaceAction_halt (ComputableInPolyTime.const false)))
    have hn0 : ComputableInPolyTime
        (fun qm : List Bool × List Bool => recoverLen i p qm.1.length == 0)
        encIn encBool :=
      (by fun_prop : ComputableInPolyTime
        (fun qm : List Bool × List Bool => decide (recoverLen i p qm.1.length = 0))
        encIn encBool).of_enc_eq fun _ =>
          congrArg encBool (by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff])
    have hn1 : ComputableInPolyTime
        (fun qm : List Bool × List Bool => recoverLen i p qm.1.length == 1)
        encIn encBool :=
      (by fun_prop : ComputableInPolyTime
        (fun qm : List Bool × List Bool => decide (recoverLen i p qm.1.length = 1))
        encIn encBool).of_enc_eq fun _ =>
          congrArg encBool (by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff])
    have hb1 : ComputableInPolyTime
        (fun qm : List Bool × List Bool =>
          OracleSpaceAction.halt (if qm.1.getD 0 false then bT else bF))
        encIn encOracleSpaceAction := by
      have hg0 : ComputableInPolyTime (fun qm : List Bool × List Bool => qm.1.getD 0 false)
          encIn encBool := by fun_prop
      exact computableInPolyTime_oracleSpaceAction_halt
        (hg0.ite' (ComputableInPolyTime.const bT) (ComputableInPolyTime.const bF))
    exact (hne.ite' hret
      (hn0.ite' (computableInPolyTime_oracleSpaceAction_halt (ComputableInPolyTime.const bNil))
        (hn1.ite' hb1 hbig))).of_enc_eq fun qm => by
      dsimp only [Function.comp_def, vStep]
      by_cases h1 : (!qm.2.isEmpty) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (recoverLen i p qm.1.length == 0) = true
        · simp [h2]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : (recoverLen i p qm.1.length == 1) = true
          · simp [h3]
          · simp only [h3, Bool.false_eq_true, ↓reduceIte]
            set s₀ := S (recoverLen i p qm.1.length)
            set uv₀ := savitchFold (s₀ + 3)
              (cfgOfMem s₀ (M.initMem (qm.1.take (recoverLen i p qm.1.length))))
              (haltCfg s₀ true) (qm.1.drop (recoverLen i p qm.1.length)) (s₀ + 1)
            by_cases h4 : (uv₀.1 == uv₀.2) = true
            · simp [h4]
            · simp only [h4, Bool.false_eq_true, ↓reduceIte]
              by_cases h5 : isRunningCfg s₀ uv₀.1 = true
              · simp only [h5, ↓reduceIte]
                cases M.step (qm.1.take (recoverLen i p qm.1.length), decodeRunningMem uv₀.1) <;>
                  rfl
              · simp [h5]
  let V : OracleTimeMachine :=
    { space := fun m => m + 1
      initMem := fun _ => []
      step := vStep
      computableInPolyTime_initMem := ComputableInPolyTime.const []
      computableInPolyTime_step := hvStep_pt
      polySpace := ⟨Polynomial.X + Polynomial.C 1, fun m => by simp⟩
      initMem_len := fun _ => by simp
      step_len := fun z mem _ => by
        dsimp only [vStep]
        split_ifs <;> try trivial
        cases M.step _ with
        | halt _ => trivial
        | next _ => trivial
        | query q0 m0 m1 =>
          dsimp only
          split_ifs with hq
          · exact ⟨by omega, by simp, by simp⟩
          · trivial
      timeBound := Polynomial.C 2 }
  -- Helper lemmas evaluating `V.eval O z` from `vStep (z, [])`.
  have hV_eval_halt (z : List Bool) (a : Bool) (h : vStep (z, []) = .halt a) :
      V.eval O z = a := by
    have htb : V.timeBound.eval z.length = 2 := by simp [V]
    change (OracleSpaceMachine.runSteps V.toOracleSpaceMachine O z
      (V.timeBound.eval z.length) []).getD false = a
    rw [htb, show (2 : ℕ) = 1 + 1 from rfl, OracleSpaceMachine.runSteps_succ]
    change (match vStep (z, []) with
      | .halt b => some b
      | .next m => V.toOracleSpaceMachine.runSteps O z 1 m
      | .query q m0 m1 => V.toOracleSpaceMachine.runSteps O z 1 (if O q then m1 else m0)).getD
        false = a
    rw [h]; rfl
  have hV_eval_query (z q₀ : List Bool) (b0 b1 : Bool)
      (h : vStep (z, []) = .query q₀ [b0] [b1]) :
      V.eval O z = if O q₀ then b1 else b0 := by
    have htb : V.timeBound.eval z.length = 2 := by simp [V]
    change (OracleSpaceMachine.runSteps V.toOracleSpaceMachine O z
      (V.timeBound.eval z.length) []).getD false = _
    rw [htb, show (2 : ℕ) = 1 + 1 from rfl, OracleSpaceMachine.runSteps_succ]
    change (match vStep (z, []) with
      | .halt b => some b
      | .next m => V.toOracleSpaceMachine.runSteps O z 1 m
      | .query q m0 m1 => V.toOracleSpaceMachine.runSteps O z 1 (if O q then m1 else m0)).getD
        false = _
    rw [h]
    dsimp only
    cases O q₀ <;>
      simp [OracleSpaceMachine.runSteps_succ, V, vStep]
  -- Verify `V.eval O (x ++ wbits)` on inputs of length `n` with `|wbits| = n ^ i * p.eval n`.
  have hV_eval_ge2 (x wbits : List Bool) (hn : 2 ≤ x.length)
      (hw : wbits.length = x.length ^ i * p.eval x.length) :
      let n := x.length
      let s := S n
      let uv := savitchFold (s + 3) (cfgOfMem s (M.initMem x)) (haltCfg s true) wbits (s + 1)
      V.eval O (x ++ wbits) = reach (stepEdgeOfMachine M S O x) (s + 3) 0 uv.1 uv.2 := by
    intro n s uv
    have hlen : (x ++ wbits).length = n + n ^ i * p.eval n := by simp [n, hw]
    have hrec : recoverLen i p (x ++ wbits).length = n := by
      rw [hlen]; exact recoverLen_spec hp_mono n
    have htake : (x ++ wbits).take n = x := by
      rw [List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
    have hdrop : (x ++ wbits).drop n = wbits := by
      rw [List.drop_append, List.drop_eq_nil_of_le le_rfl, List.nil_append, Nat.sub_self,
        List.drop_zero]
    have hs_le_len : s ≤ (x ++ wbits).length := by
      have h1 : 1 ≤ n ^ i := Nat.one_le_pow _ _ (by omega)
      have h2 : s ≤ p.eval n := by rw [hp_eval]; omega
      rw [hlen]; nlinarith
    have hvStep_eq : vStep (x ++ wbits, []) =
        if (uv.1 == uv.2) = true then OracleSpaceAction.halt true
        else if isRunningCfg s uv.1 = true then
          match M.step (x, decodeRunningMem uv.1) with
          | .halt a => .halt (decide (uv.2 = haltCfg s a))
          | .next m' => .halt (decide (m'.length ≤ s ∧ uv.2 = cfgOfMem s m'))
          | .query q₀ m0 m1 =>
            if q₀.length ≤ s ∧ q₀.length ≤ (x ++ wbits).length ∧ m0.length ≤ s ∧
                m1.length ≤ s then
              .query q₀ [decide (uv.2 = cfgOfMem s m0)] [decide (uv.2 = cfgOfMem s m1)]
            else .halt false
        else .halt false := by
      simp only [vStep, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrec,
        show (n == 0) = false from beq_false_of_ne (by omega),
        show (n == 1) = false from beq_false_of_ne (by omega), htake, hdrop]
      rfl
    simp only [reach, stepEdgeOfMachine_eq, show S x.length = s from rfl]
    by_cases huv : uv.1 = uv.2
    · have hst : vStep (x ++ wbits, []) = .halt true := by
        rw [hvStep_eq, beq_iff_eq.mpr huv]; rfl
      rw [hV_eval_halt _ _ hst, huv]; simp
    · rw [beq_false_of_ne huv] at hvStep_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hvStep_eq
      simp only [huv, decide_false, Bool.false_or]
      by_cases hr : isRunningCfg s uv.1 = true
      · simp only [hr, ↓reduceIte] at hvStep_eq ⊢
        cases hst : M.step (x, decodeRunningMem uv.1) with
        | halt a =>
          rw [hst] at hvStep_eq
          exact hV_eval_halt _ _ hvStep_eq
        | next m' =>
          rw [hst] at hvStep_eq
          exact hV_eval_halt _ _ hvStep_eq
        | query q₀ m0 m1 =>
          rw [hst] at hvStep_eq
          dsimp only at hvStep_eq
          by_cases hq : q₀.length ≤ s ∧ m0.length ≤ s ∧ m1.length ≤ s
          · have hq' : q₀.length ≤ s ∧ q₀.length ≤ (x ++ wbits).length ∧
                m0.length ≤ s ∧ m1.length ≤ s := ⟨hq.1, hq.1.trans hs_le_len, hq.2.1, hq.2.2⟩
            simp only [hq'] at hvStep_eq
            rw [hV_eval_query _ _ _ _ hvStep_eq]
            cases ho : O q₀ <;> simp [ho, hq.1, hq.2.1, hq.2.2]
          · have hq' : ¬(q₀.length ≤ s ∧ q₀.length ≤ (x ++ wbits).length ∧
                m0.length ≤ s ∧ m1.length ≤ s) := fun h => hq ⟨h.1, h.2.2.1, h.2.2.2⟩
            simp only [hq'] at hvStep_eq
            rw [hV_eval_halt _ _ hvStep_eq]
            symm; rw [decide_eq_false_iff_not]; intro h; exact hq ⟨h.1, h.2.1, h.2.2.1⟩
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hvStep_eq ⊢
        exact hV_eval_halt _ _ hvStep_eq
  -- Connect `M.run O x` to `reach (stepEdgeOfMachine M S O x) (S x.length + 3) (S x.length + 1)`.
  have hreach_spec (x : List Bool) :
      let s := S x.length
      (M.run O x = some true →
        reach (stepEdgeOfMachine M S O x) (s + 3) (s + 1)
          (cfgOfMem s (M.initMem x)) (haltCfg s true) = true) ∧
      (M.run O x = some false →
        reach (stepEdgeOfMachine M S O x) (s + 3) (s + 1)
          (cfgOfMem s (M.initMem x)) (haltCfg s true) = false) := by
    intro s
    have hinit_le : (M.initMem x).length ≤ s := (M.initMem_len x).trans (hMS x.length)
    let R := fun a b : List Bool =>
      a.length = s + 3 ∧ b.length = s + 3 ∧ stepEdgeOfMachine M S O x a b = true
    have hR_step (mem : List Bool) (hm : mem.length ≤ M.space x.length) :
        match M.step (x, mem) with
        | .halt a => R (cfgOfMem s mem) (haltCfg s a)
        | .next mem' => R (cfgOfMem s mem) (cfgOfMem s mem')
        | .query q₀ m0 m1 => R (cfgOfMem s mem) (cfgOfMem s (if O q₀ then m1 else m0)) := by
      have hms : mem.length ≤ s := hm.trans (hMS x.length)
      have hwf := M.step_len x mem hm
      cases hst : M.step (x, mem) with
      | halt a =>
        exact ⟨length_cfgOfMem hms, length_haltCfg s a, by
          simp [stepEdgeOfMachine_eq, show S x.length = s from rfl, isRunningCfg_cfgOfMem hms,
            decodeRunningMem_cfgOfMem hms, hst]⟩
      | next mem' =>
        rw [hst] at hwf
        have hm' : mem'.length ≤ s := hwf.trans (hMS x.length)
        exact ⟨length_cfgOfMem hms, length_cfgOfMem hm', by
          simp [stepEdgeOfMachine_eq, show S x.length = s from rfl, isRunningCfg_cfgOfMem hms,
            decodeRunningMem_cfgOfMem hms, hst, hm']⟩
      | query q₀ m0 m1 =>
        rw [hst] at hwf
        have hq0 : q₀.length ≤ s := hwf.1.trans (hMS x.length)
        have hm0 : m0.length ≤ s := hwf.2.1.trans (hMS x.length)
        have hm1 : m1.length ≤ s := hwf.2.2.trans (hMS x.length)
        have hmb : (if O q₀ then m1 else m0).length ≤ s := by
          by_cases ho : O q₀ = true
          · simp only [ho, ↓reduceIte]; exact hm1
          · simp only [ho, Bool.false_eq_true, ↓reduceIte]; exact hm0
        exact ⟨length_cfgOfMem hms, length_cfgOfMem hmb, by
          simp only [stepEdgeOfMachine_eq, show S x.length = s from rfl, isRunningCfg_cfgOfMem hms,
            ↓reduceIte, decodeRunningMem_cfgOfMem hms, hst, decide_eq_true_eq]
          exact ⟨hq0, hm0, hm1, trivial⟩⟩
    have hR_det (a b₁ b₂ : List Bool) (h1 : R a b₁) (h2 : R a b₂) : b₁ = b₂ := by
      have he1 := h1.2.2; have he2 := h2.2.2
      simp only [stepEdgeOfMachine_eq, show S x.length = s from rfl] at he1 he2
      by_cases hr : isRunningCfg s a = true
      · simp only [hr, ↓reduceIte] at he1 he2
        cases hst : M.step (x, decodeRunningMem a) with
        | halt c =>
          rw [hst] at he1 he2; simp only [decide_eq_true_eq] at he1 he2; rw [he1, he2]
        | next m =>
          rw [hst] at he1 he2; simp only [decide_eq_true_eq] at he1 he2; rw [he1.2, he2.2]
        | query q0 m0 m1 =>
          rw [hst] at he1 he2; simp only [decide_eq_true_eq] at he1 he2; rw [he1.2.2.2, he2.2.2.2]
      · simp [hr] at he1
    have hR_halt (a : Bool) (c : List Bool) (h : R (haltCfg s a) c) : False := by
      have he := h.2.2
      simp [stepEdgeOfMachine_eq, show S x.length = s from rfl, isRunningCfg_haltCfg] at he
    have hrun_rel : ∀ (t : ℕ) (mem : List Bool) (b : Bool), mem.length ≤ M.space x.length →
        M.runSteps O x t mem = some b →
        Relation.RelatesWithinSteps R (cfgOfMem s mem) (haltCfg s b) t := by
      intro t
      induction t with
      | zero => intro _ _ _ h; simp [OracleSpaceMachine.runSteps_zero] at h
      | succ t ih =>
        intro mem b hm hrun
        simp only [OracleSpaceMachine.runSteps_succ] at hrun
        have hwf := M.step_len x mem hm
        have hstep := hR_step mem hm
        cases hst : M.step (x, mem) with
        | halt a =>
          rw [hst] at hrun hstep; obtain rfl := Option.some.inj hrun
          exact Relation.RelatesWithinSteps.mono (by omega : 1 ≤ t + 1)
            (Relation.RelatesWithinSteps.single (r := R) hstep)
        | next mem' =>
          rw [hst] at hrun hwf hstep
          rw [show t + 1 = 1 + t by omega]
          exact (Relation.RelatesWithinSteps.single (r := R) hstep).trans (ih mem' b hwf hrun)
        | query q₀ m0 m1 =>
          rw [hst] at hrun hwf hstep
          have hmb : (if O q₀ then m1 else m0).length ≤ M.space x.length := by
            by_cases ho : O q₀ = true
            · simp [ho, hwf.2.2]
            · simp [ho, hwf.2.1]
          rw [show t + 1 = 1 + t by omega]
          exact (Relation.RelatesWithinSteps.single (r := R) hstep).trans (ih _ b hmb hrun)
    have hdet_sink : ∀ (n₁ n₂ : ℕ) (u v₁ v₂ : List Bool),
        Relation.RelatesWithinSteps R u v₁ n₁ → Relation.RelatesWithinSteps R u v₂ n₂ →
        (∀ c, ¬R v₁ c) → (∀ c, ¬R v₂ c) → v₁ = v₂ := by
      intro n₁
      induction n₁ with
      | zero =>
        intro n₂ u v₁ v₂ h1 h2 hs1 _
        obtain rfl : u = v₁ := Relation.RelatesWithinSteps.zero h1
        clear h1
        induction n₂ generalizing u with
        | zero => exact Relation.RelatesWithinSteps.zero h2
        | succ n₂ ih2 =>
          rw [show n₂ + 1 = 1 + n₂ by omega, Relation.RelatesWithinSteps.add_iff] at h2
          obtain ⟨w, h1w, hrest⟩ := h2
          rw [Relation.RelatesWithinSteps.one_iff] at h1w
          cases h1w with
          | refl => exact ih2 u hrest hs1
          | single hw => exact absurd hw (hs1 w)
      | succ n₁ ih =>
        intro n₂ u v₁ v₂ h1 h2 hs1 hs2
        rw [show n₁ + 1 = 1 + n₁ by omega, Relation.RelatesWithinSteps.add_iff] at h1
        obtain ⟨w₁, h1w, hr₁⟩ := h1
        rw [Relation.RelatesWithinSteps.one_iff] at h1w
        cases h1w with
        | refl => exact ih n₂ u v₁ v₂ hr₁ h2 hs1 hs2
        | single hw₁ =>
          induction n₂ with
          | zero =>
            obtain rfl : u = v₂ := Relation.RelatesWithinSteps.zero h2
            exact absurd hw₁ (hs2 w₁)
          | succ n₂ ih2 =>
            rw [show n₂ + 1 = 1 + n₂ by omega, Relation.RelatesWithinSteps.add_iff] at h2
            obtain ⟨w₂, h2w, hr₂⟩ := h2
            rw [Relation.RelatesWithinSteps.one_iff] at h2w
            cases h2w with
            | refl => exact ih2 hr₂
            | single hw₂ =>
              obtain rfl : w₁ = w₂ := hR_det u w₁ w₂ hw₁ hw₂
              exact ih n₂ w₁ v₁ v₂ hr₁ hr₂ hs1 hs2
    constructor
    · intro ht
      rw [reach_iff (length_cfgOfMem hinit_le) (length_haltCfg s true)]
      have hrel := hrun_rel (M.maxSteps x.length) (M.initMem x) true (M.initMem_len x) ht
      exact Relation.RelatesWithinSteps.mono
        (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (hMS x.length) 1)) hrel
    · intro hf
      rw [Bool.eq_false_iff]; intro ht
      rw [reach_iff (length_cfgOfMem hinit_le) (length_haltCfg s true)] at ht
      have hrel_f := hrun_rel (M.maxSteps x.length) (M.initMem x) false (M.initMem_len x) hf
      have heq := hdet_sink _ _ _ _ _ ht hrel_f (hR_halt true) (hR_halt false)
      simp [haltCfg_eq] at heq
  -- Finish membership in `PromisePolySigmaPWithOracle O i ⊆ PromisePolyPHWithOracle O`.
  refine Set.mem_iUnion.mpr ⟨i, p, V, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hn : 2 ≤ x.length
    · have hle : 2 * (S x.length + 1) ≤ x.length ^ i := h2S_le x.length hn
      rw [show List.replicate (x.length ^ i) (p.eval x.length) =
          List.replicate (2 * (S x.length + 1)) (S x.length + 3) ++
            List.replicate (x.length ^ i - 2 * (S x.length + 1)) (S x.length + 3) by
          rw [← List.replicate_add, hp_eval]; congr 1; omega]
      rw [alternation_append]
      have heven : (List.replicate (2 * (S x.length + 1)) (S x.length + 3)).length % 2 = 0 := by
        simp
      simp only [heven, ↓reduceIte]
      have hlen_mono : ∀ q ns (P Q : List Bool → Prop),
          (∀ w, w.length = ns.sum → P w → Q w) → Alternation q ns P → Alternation q ns Q := by
        intro q ns; induction ns generalizing q with
        | nil => intro P Q h hP; exact h [] rfl hP
        | cons _ _ ih =>
          intro P Q h hP; cases q
          · exact fun w hw => ih true _ _ (fun v hv => h (w ++ v) (by simp [hw, hv])) (hP w hw)
          · obtain ⟨w, hw, hP'⟩ := hP
            exact ⟨w, hw, ih false _ _ (fun v hv => h (w ++ v) (by simp [hw, hv])) hP'⟩
      have hsav := (savitch_alternation_iff (S x.length + 3) (by omega) (stepEdgeOfMachine M S O x)
        (S x.length + 1) (cfgOfMem (S x.length) (M.initMem x)) (haltCfg (S x.length) true)
        (length_cfgOfMem ((M.initMem_len x).trans (hMS x.length)))
        (length_haltCfg (S x.length) true)).mpr ((hreach_spec x).1 (hyes x hx))
      refine hlen_mono true _ _ _ (fun w₁ hw₁ h1 => ?_) hsav
      rw [List.sum_replicate, smul_eq_mul] at hw₁
      refine hlen_mono true _ _ _ (fun w₂ hw₂ h2 => ?_) ((alternation_const true _ _).mpr h1)
      rw [List.sum_replicate, smul_eq_mul] at hw₂
      have hw_tot : (w₁ ++ w₂).length = x.length ^ i * p.eval x.length := by
        rw [List.length_append, hw₁, hw₂, hp_eval, ← Nat.add_mul]; congr 1; omega
      rw [hV_eval_ge2 x (w₁ ++ w₂) hn hw_tot]
      have hfold_eq : savitchFold (S x.length + 3) (cfgOfMem (S x.length) (M.initMem x))
          (haltCfg (S x.length) true) (w₁ ++ w₂) (S x.length + 1) =
          savitchFold (S x.length + 3) (cfgOfMem (S x.length) (M.initMem x))
          (haltCfg (S x.length) true) w₁ (S x.length + 1) := by
        unfold savitchFold
        refine List.foldl_ext _ _ _ fun st r hr => ?_
        rw [List.mem_range] at hr
        have hlt1 : 2 * r * (S x.length + 3) + (S x.length + 3) ≤ w₁.length := by
          rw [hw₁]; nlinarith
        have hlt2 : (2 * r + 1) * (S x.length + 3) < w₁.length := by
          rw [hw₁]; nlinarith
        have ht : ((w₁ ++ w₂).drop (2 * r * (S x.length + 3))).take (S x.length + 3) =
            (w₁.drop (2 * r * (S x.length + 3))).take (S x.length + 3) := by
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega)]
        have hd : (w₁ ++ w₂).getD ((2 * r + 1) * (S x.length + 3)) false =
            w₁.getD ((2 * r + 1) * (S x.length + 3)) false := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt2]
        rw [ht, hd]
      rw [hfold_eq]; exact h2
    · -- Small inputs `x.length < 2`: `x ∈ {[], [false], [true]}`.
      have hrun := hyes x hx
      cases x with
      | nil =>
        have hz0 : (0 : ℕ) ^ i = 0 := Nat.zero_pow (by omega)
        simp only [List.length_nil, hz0, List.replicate_zero, Alternation, List.nil_append]
        have hrec0 : recoverLen i p 0 = 0 := by
          simpa [hz0] using recoverLen_spec (i := i) hp_mono 0
        have hst : vStep ([], []) = .halt bNil := by simp [vStep, hrec0]
        rw [hV_eval_halt _ _ hst]; simp [bNil, hrun]
      | cons b rest =>
        cases rest with
        | nil =>
          simp only [List.length_singleton, one_pow, List.replicate_one, Alternation,
            List.append_nil]
          refine ⟨List.replicate (p.eval 1) false, List.length_replicate, ?_⟩
          have hrec1 : recoverLen i p ([b] ++ List.replicate (p.eval 1) false).length = 1 := by
            have := recoverLen_spec (i := i) hp_mono 1
            simpa [add_comm] using this
          have hst : vStep ([b] ++ List.replicate (p.eval 1) false, []) =
              .halt (if b then bT else bF) := by
            dsimp only [vStep]
            simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrec1]
            cases b <;> rfl
          rw [hV_eval_halt _ _ hst]
          cases b <;> simp [bF, bT, hrun]
        | cons _ _ => simp at hn
  · by_cases hn : 2 ≤ x.length
    · have hle : 2 * (S x.length + 1) ≤ x.length ^ i := h2S_le x.length hn
      rw [show List.replicate (x.length ^ i) (p.eval x.length) =
          List.replicate (2 * (S x.length + 1)) (S x.length + 3) ++
            List.replicate (x.length ^ i - 2 * (S x.length + 1)) (S x.length + 3) by
          rw [← List.replicate_add, hp_eval]; congr 1; omega]
      have hnot_sav : ¬Alternation true (List.replicate (2 * (S x.length + 1)) (S x.length + 3))
          (fun w₁ =>
            let uv := savitchFold (S x.length + 3) (cfgOfMem (S x.length) (M.initMem x))
              (haltCfg (S x.length) true) w₁ (S x.length + 1)
            reach (stepEdgeOfMachine M S O x) (S x.length + 3) 0 uv.1 uv.2 = true) := by
        rw [savitch_alternation_iff (S x.length + 3) (by omega) (stepEdgeOfMachine M S O x)
          (S x.length + 1) (cfgOfMem (S x.length) (M.initMem x)) (haltCfg (S x.length) true)
          (length_cfgOfMem ((M.initMem_len x).trans (hMS x.length)))
          (length_haltCfg (S x.length) true), (hreach_spec x).2 (hno x hx)]
        simp
      have halt_false : Alternation false (List.replicate (2 * (S x.length + 1)) (S x.length + 3))
          (fun w₁ =>
            let uv := savitchFold (S x.length + 3) (cfgOfMem (S x.length) (M.initMem x))
              (haltCfg (S x.length) true) w₁ (S x.length + 1)
            reach (stepEdgeOfMachine M S O x) (S x.length + 3) 0 uv.1 uv.2 = false) := by
        have h := not_alternation.mp hnot_sav
        have hmono : ∀ q ns (P Q : List Bool → Prop), (∀ z, P z → Q z) →
            Alternation q ns P → Alternation q ns Q := by
          intro q ns; induction ns generalizing q with
          | nil => intro P Q h' hP; exact h' [] hP
          | cons _ _ ih =>
            intro P Q h' hP; cases q
            · exact fun w hw => ih true _ _ (fun v => h' (w ++ v)) (hP w hw)
            · obtain ⟨w, hw, hP'⟩ := hP; exact ⟨w, hw, ih false _ _ (fun v => h' (w ++ v)) hP'⟩
        exact hmono false _ _ _ (fun _ hz => Bool.eq_false_iff.mpr hz) h
      rw [alternation_append]
      have heven : (List.replicate (2 * (S x.length + 1)) (S x.length + 3)).length % 2 = 0 := by
        simp
      simp only [heven, ↓reduceIte]
      have hlen_mono : ∀ q ns (P Q : List Bool → Prop),
          (∀ w, w.length = ns.sum → P w → Q w) → Alternation q ns P → Alternation q ns Q := by
        intro q ns; induction ns generalizing q with
        | nil => intro P Q h hP; exact h [] rfl hP
        | cons _ _ ih =>
          intro P Q h hP; cases q
          · exact fun w hw => ih true _ _ (fun v hv => h (w ++ v) (by simp [hw, hv])) (hP w hw)
          · obtain ⟨w, hw, hP'⟩ := hP
            exact ⟨w, hw, ih false _ _ (fun v hv => h (w ++ v) (by simp [hw, hv])) hP'⟩
      refine hlen_mono false _ _ _ (fun w₁ hw₁ h1 => ?_) halt_false
      rw [List.sum_replicate, smul_eq_mul] at hw₁
      refine hlen_mono false _ _ _ (fun w₂ hw₂ h2 => ?_) ((alternation_const false _ _).mpr h1)
      rw [List.sum_replicate, smul_eq_mul] at hw₂
      have hw_tot : (w₁ ++ w₂).length = x.length ^ i * p.eval x.length := by
        rw [List.length_append, hw₁, hw₂, hp_eval, ← Nat.add_mul]; congr 1; omega
      rw [hV_eval_ge2 x (w₁ ++ w₂) hn hw_tot]
      have hfold_eq : savitchFold (S x.length + 3) (cfgOfMem (S x.length) (M.initMem x))
          (haltCfg (S x.length) true) (w₁ ++ w₂) (S x.length + 1) =
          savitchFold (S x.length + 3) (cfgOfMem (S x.length) (M.initMem x))
          (haltCfg (S x.length) true) w₁ (S x.length + 1) := by
        unfold savitchFold
        refine List.foldl_ext _ _ _ fun st r hr => ?_
        rw [List.mem_range] at hr
        have hlt1 : 2 * r * (S x.length + 3) + (S x.length + 3) ≤ w₁.length := by
          rw [hw₁]; nlinarith
        have hlt2 : (2 * r + 1) * (S x.length + 3) < w₁.length := by
          rw [hw₁]; nlinarith
        have ht : ((w₁ ++ w₂).drop (2 * r * (S x.length + 3))).take (S x.length + 3) =
            (w₁.drop (2 * r * (S x.length + 3))).take (S x.length + 3) := by
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega)]
        have hd : (w₁ ++ w₂).getD ((2 * r + 1) * (S x.length + 3)) false =
            w₁.getD ((2 * r + 1) * (S x.length + 3)) false := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt2]
        rw [ht, hd]
      rw [hfold_eq]; exact h2
    · have hrun := hno x hx
      cases x with
      | nil =>
        have hz0 : (0 : ℕ) ^ i = 0 := Nat.zero_pow (by omega)
        simp only [List.length_nil, hz0, List.replicate_zero, Alternation, List.nil_append]
        have hrec0 : recoverLen i p 0 = 0 := by
          simpa [hz0] using recoverLen_spec (i := i) hp_mono 0
        have hst : vStep ([], []) = .halt bNil := by simp [vStep, hrec0]
        rw [hV_eval_halt _ _ hst]; simp [bNil, hrun]
      | cons b rest =>
        cases rest with
        | nil =>
          simp only [List.length_singleton, one_pow, List.replicate_one, Alternation,
            List.append_nil]
          intro w hw
          have hrec1 : recoverLen i p ([b] ++ w).length = 1 := by
            have := recoverLen_spec (i := i) hp_mono 1
            simpa [hw, add_comm] using this
          have hst : vStep ([b] ++ w, []) = .halt (if b then bT else bF) := by
            dsimp only [vStep]
            simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrec1]
            cases b <;> rfl
          rw [hV_eval_halt _ _ hst]
          cases b <;> simp [bF, bT, hrun]
        | cons _ _ => simp at hn


end Papers.arxiv_2504_19470
