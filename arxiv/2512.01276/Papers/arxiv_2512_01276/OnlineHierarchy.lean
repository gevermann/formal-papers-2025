module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "Samplability makes learning easier", arXiv:2512.01276,
   https://arxiv.org/abs/2512.01276. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Basic
public import Papers.arxiv_2512_01276.Defs

import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_01276.FastPRG
import Papers.arxiv_2512_01276.OnlineStatistical
import Papers.arxiv_2512_01276.SpacVsPac
import Papers.arxiv_2512_01276.SpacVsSpacPRG

/-!
# Online Samplability Hierarchy (`arXiv:2512.01276`, §7.2)

This module formalizes Section 7.2 (`online.tex:142-200`):

- `exists_counterAdversary`: explicit `n + 3`-bit binary-counter `CircuitAdversary` of size
  `≤ S_H + 13 * n + 23` valid for `restrictClass H all` that forces `≥ |H|` mistakes against
  every online learner.
- `thm_thm3_online` (`online.tex:142-200`): online hierarchy separation between size-`s`
  adversaries (`O(s log s)` mistakes) and a size-`O(n * s * log^2(s + 2))` binary-counter
  adversary (`≥ 2^n / 4` mistakes).
-/

public section

namespace Papers.arxiv_2512_01276

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Probability
open Cslib.MachineLearning.PACLearning Cslib.MachineLearning.OnlineLearning.MistakeBound
open scoped BigOperators ENNReal

private theorem outerMeasure_biUnion_finset_le_oh {α ι : Type*} (μ : PMF α) (s : Finset ι)
    (f : ι → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ s, f i)).toReal ≤ ∑ i ∈ s, (μ.toOuterMeasure (f i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show μ.toOuterMeasure ∅ = 0 from μ.toOuterMeasure.empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top μ _,
       Cslib.Probability.PMF.toOuterMeasure_ne_top μ _⟩)
      (MeasureTheory.measure_union_le _ _)).trans ?_
    rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)]
    linarith

/-! ### Little-Endian Ripple-Carry Counter -/

/-- Little-endian binary decoding of `BitString n` into `{0, ..., 2 ^ n - 1}`. -/
private def bitsToNatLE : ∀ {n : ℕ}, BitString n → ℕ
  | 0, _ => 0
  | _ + 1, x => (if x 0 then 1 else 0) + 2 * bitsToNatLE (Fin.tail x)

private theorem bitsToNatLE_lt : ∀ {n : ℕ} (x : BitString n), bitsToNatLE x < 2 ^ n
  | 0, _ => by simp [bitsToNatLE]
  | n + 1, x => by
    simp only [bitsToNatLE, pow_succ']
    have := bitsToNatLE_lt (Fin.tail x)
    split_ifs <;> omega

private theorem bitsToNatLE_zero (n : ℕ) : bitsToNatLE (fun _ : Fin n => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if false then 1 else 0) + 2 * bitsToNatLE (fun _ : Fin n => false) = 0
    rw [ih]; rfl

private theorem bitsToNatLE_injective : ∀ {n : ℕ}, Function.Injective (bitsToNatLE (n := n)) := by
  intro n
  induction n with
  | zero => intro a b _; funext i; exact i.elim0
  | succ n ih =>
    intro a b hab
    simp only [bitsToNatLE] at hab
    have h0 : a 0 = b 0 := by
      cases ha : a 0 <;> cases hb : b 0 <;> simp [ha, hb] at hab ⊢ <;> omega
    have htail : Fin.tail a = Fin.tail b := ih (by
      cases ha : a 0 <;> simp [ha, ← h0] at hab <;> omega)
    funext i
    refine Fin.cases h0 (fun j => congrFun htail j) i

/-- Little-endian ripple-carry chain: `c_0 = true`, `c_{i+1} = c_i && x_i`. -/
private def incCarryLE {n : ℕ} (x : BitString n) : ℕ → Bool
  | 0 => true
  | i + 1 => incCarryLE x i && if h : i < n then x ⟨i, h⟩ else false

/-- Little-endian ripple-carry increment: `out_i = x_i ^^ c_i`. -/
private def incLE {n : ℕ} (x : BitString n) : BitString n :=
  fun i => x i ^^ incCarryLE x i.1

private theorem incCarryLE_succ_eq {n : ℕ} (x : BitString (n + 1)) :
    ∀ k ≤ n, incCarryLE x (k + 1) = (x 0 && incCarryLE (Fin.tail x) k)
  | 0, _ => by simp [incCarryLE]
  | k + 1, hk => by
    have ih := incCarryLE_succ_eq x k (by omega)
    change (incCarryLE x (k + 1) && if h : k + 1 < n + 1 then x ⟨k + 1, h⟩ else false) =
      (x 0 && (incCarryLE (Fin.tail x) k && if h : k < n then Fin.tail x ⟨k, h⟩ else false))
    rw [ih, dite_eq_left (by omega : k + 1 < n + 1), dite_eq_left (by omega : k < n)]
    simp only [Fin.tail, Fin.succ_mk]
    cases x 0 <;> cases incCarryLE (Fin.tail x) k <;> cases x ⟨k + 1, by omega⟩ <;> rfl

private theorem bitsToNatLE_incLE : ∀ {n : ℕ} (x : BitString n),
    bitsToNatLE (incLE x) = (bitsToNatLE x + 1) % 2 ^ n := by
  intro n
  induction n with
  | zero => intro x; simp [bitsToNatLE]
  | succ n ih =>
    intro x
    have htail (j : Fin n) : incCarryLE x (j.1 + 1) = (x 0 && incCarryLE (Fin.tail x) j.1) :=
      incCarryLE_succ_eq x j.1 j.2.le
    cases hx0 : x 0 with
    | false =>
      have hinc_tail : Fin.tail (incLE x) = Fin.tail x := by
        funext j
        simp only [Fin.tail, incLE, Fin.val_succ, htail j, hx0, Bool.false_and, Bool.xor_false]
      have hinc0 : incLE x 0 = true := by simp [incLE, incCarryLE, hx0]
      simp only [bitsToNatLE, hinc0, hx0, ↓reduceIte, Bool.false_eq_true, hinc_tail]
      have hlt := bitsToNatLE_lt (Fin.tail x)
      rw [Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]
      omega
    | true =>
      have hinc_tail : Fin.tail (incLE x) = incLE (Fin.tail x) := by
        funext j
        simp only [Fin.tail, incLE, Fin.val_succ, htail j, hx0, Bool.true_and]
      have hinc0 : incLE x 0 = false := by simp [incLE, incCarryLE, hx0]
      simp only [bitsToNatLE, hinc0, hx0, Bool.false_eq_true, ↓reduceIte, hinc_tail, ih]
      rw [zero_add, pow_succ']
      have hmod : 2 * ((bitsToNatLE (Fin.tail x) + 1) % 2 ^ n) =
          (2 * (bitsToNatLE (Fin.tail x) + 1)) % (2 * 2 ^ n) :=
        (Nat.mul_mod_mul_left 2 (bitsToNatLE (Fin.tail x) + 1) (2 ^ n)).symm
      rw [hmod]
      congr 1; ring

private theorem incCarryLE_n_iff {n : ℕ} (x : BitString n) :
    incCarryLE x n = true ↔ bitsToNatLE x + 1 = 2 ^ n := by
  induction n with
  | zero => simp [incCarryLE, bitsToNatLE]
  | succ n ih =>
    rw [incCarryLE_succ_eq x n le_rfl, Bool.and_eq_true, ih (Fin.tail x)]
    simp only [bitsToNatLE, pow_succ']
    have hlt := bitsToNatLE_lt (Fin.tail x)
    cases hx0 : x 0 <;> simp <;> omega

/-! ### Binary-Counter Adversary Circuit Synthesis -/

/-- The `n`-bit binary counter adversary transition function for `restrictClass H all`
(`online.tex:172-180`): maintains `(cnt : BitString n, started, isDone, lastLbl)` (`n + 3` bits).
Sweeps all `2^n` strings in little-endian order, forcing a mistake on every `x ∈ H`, and repeats
`(allOnes, lastLbl)` once finished so every prefix transcript stays realizable. -/
private def counterStepFn (n : ℕ) (H : Finset (BitString n)) :
    BitString ((n + 3) + 1) → BitString ((n + 3) + 1 + n) := fun inp =>
  let cnt : BitString n := fun i => inp ⟨i.1, by omega⟩
  let started : Bool := inp ⟨n, by omega⟩
  let isDone : Bool := inp ⟨n + 1, by omega⟩
  let lastLbl : Bool := inp ⟨n + 2, by omega⟩
  let yPrev : Bool := inp ⟨n + 3, by omega⟩
  let atMax : Bool := incCarryLE cnt n
  let stay : Bool := isDone || atMax
  let inc : BitString n := incLE cnt
  let nextCnt : BitString n :=
    fun i => started && if stay then cnt i else inc i
  let lbl : Bool :=
    started && if isDone then lastLbl else (decide (cnt ∈ H) && !yPrev)
  let nextDone : Bool := started && stay
  let nextLastLbl : Bool := lbl
  fun outIdx =>
    if h1 : outIdx.1 < n then nextCnt ⟨outIdx.1, h1⟩
    else if h2 : outIdx.1 = n then true
    else if h3 : outIdx.1 = n + 1 then nextDone
    else if h4 : outIdx.1 = n + 2 then nextLastLbl
    else if h5 : outIdx.1 = n + 3 then lbl
    else nextCnt ⟨outIdx.1 - (n + 4), by omega⟩

private theorem synthesis_of_program_oh {σ : Signature} {U : Type*} {I : Interpretation σ U}
    {n k : ℕ} {s : Set ((Fin n → U) → U)} (args : Fin k → (Fin n → U) → U)
    (hargs : ∀ i, args i ∈ s) :
    ∀ {g : ℕ} (p : Program σ k g),
      Synthesis I s (Set.range fun w : Wire k g => fun x => p.trace I (fun i => args i x) w) g
  | _, .empty => Synthesis.of_subset (by
      rintro _ ⟨w, rfl⟩
      rcases w with i | j
      · exact hargs i
      · exact Fin.elim0 j)
  | _, .gate p line => by
      have ih := synthesis_of_program_oh (I := I) args hargs p
      have hg : Synthesis I
          (s ∪ Set.range fun w : Wire k _ => fun x => p.trace I (fun i => args i x) w)
          {fun x => I line.op (fun i => p.trace I (fun j => args j x) (line.wires i))} 1 :=
        Synthesis.gate line.op (fun i x => p.trace I (fun j => args j x) (line.wires i))
          (fun i => Or.inr ⟨line.wires i, rfl⟩)
      refine (ih.comp hg).mono Set.Subset.rfl ?_ le_rfl
      rintro _ ⟨w, rfl⟩
      rcases w with i | j
      · exact Or.inl ⟨.input i, funext fun x =>
          (Program.trace_gate_castSucc p line I _ (.input i)).symm⟩
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · exact Or.inr (Set.mem_singleton_iff.mpr (funext fun x => by
            simp [Program.trace, Program.eval_gate_last, Line.eval]; rfl))
        · exact Or.inl ⟨.gate j', funext fun x =>
            (Program.trace_gate_castSucc p line I _ (.gate j')).symm⟩

private theorem synthesis_of_circuit_oh {σ : Signature} {U : Type*} {I : Interpretation σ U}
    {n k m : ℕ} {s : Set ((Fin n → U) → U)} (c : Circuit σ k m)
    (args : Fin k → (Fin n → U) → U) (hargs : ∀ i, args i ∈ s) :
    Synthesis I s (Set.range fun j : Fin m => fun x => c.eval I (fun i => args i x) j) c.size :=
  (synthesis_of_program_oh args hargs c.program).mono Set.Subset.rfl
    (by rintro _ ⟨j, rfl⟩; exact ⟨c.outputs j, rfl⟩) le_rfl

private theorem synthesis_mux_oh {n : ℕ} {s : Set (BooleanFunction n)}
    {cond f g : BooleanFunction n} (hc : cond ∈ s) (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis Boolean.interpretation s {fun x => if cond x then f x else g x} 4 := by
  have h1 := ((Synthesis.of_mem hc).and (Synthesis.of_mem hf)).or
    ((Synthesis.of_mem hc).not.and (Synthesis.of_mem hg))
  have heq : (fun x => (cond x && f x) || (!cond x && g x)) =
      (fun x => if cond x then f x else g x) := by
    funext x; cases cond x <;> simp
  exact heq ▸ h1.mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Circuit complexity of `counterStepFn n H`: at most `S_H + 12 * n + 20` De Morgan gates. -/
private theorem complexity_counterStepFn_le (n : ℕ) (H : Finset (BitString n)) :
    complexity Boolean.interpretation (counterStepFn n H) ≤
      complexity Boolean.interpretation (single fun x : BitString n => decide (x ∈ H)) +
        12 * n + 20 := by
  let S_H := complexity Boolean.interpretation (single fun x : BitString n => decide (x ∈ H))
  obtain ⟨c_H, hc_H, hc_H_sz⟩ := exists_computes_size_eq_complexity (I := Boolean.interpretation)
    (f := single fun x : BitString n => decide (x ∈ H))
  let W := (n + 3) + 1
  let cntFn (inp : BitString W) : BitString n := fun i => inp ⟨i.1, by omega⟩
  let s0 : Set (BooleanFunction W) := inputs W ∪ ({fun _ => false} ∪ {fun _ => true})
  have h0 : Synthesis Boolean.interpretation (inputs W) ({fun _ => false} ∪ {fun _ => true}) 2 :=
    (Synthesis.const false).union (Synthesis.const true)
  -- Step 1: carries `incCarryLE (cntFn inp) j` for `j ≤ n` (`n` gates).
  have hcarries : ∀ k ≤ n, Synthesis Boolean.interpretation s0
      (Set.range fun j : Fin (k + 1) => fun inp : BitString W => incCarryLE (cntFn inp) j.1) k := by
    intro k hk
    induction k with
    | zero =>
      refine Synthesis.of_subset ?_
      rintro _ ⟨j, rfl⟩
      exact Or.inr (Or.inr (funext fun _ => by simp [incCarryLE]))
    | succ k ih =>
      have hprev := ih (by omega)
      set sk : Set (BooleanFunction W) :=
        s0 ∪ Set.range fun j : Fin (k + 1) => fun inp : BitString W => incCarryLE (cntFn inp) j.1
      have hstep : Synthesis Boolean.interpretation sk
          {fun inp : BitString W => incCarryLE (cntFn inp) (k + 1)} 1 := by
        have hand := (Synthesis.of_mem (s := sk) (Or.inr ⟨⟨k, by omega⟩, rfl⟩)).and
          (Synthesis.of_mem (s := sk) (Or.inl (Or.inl ⟨⟨k, by omega⟩, rfl⟩)))
        have heq : (fun inp : BitString W => incCarryLE (cntFn inp) k && inp ⟨k, by omega⟩) =
            (fun inp : BitString W => incCarryLE (cntFn inp) (k + 1)) := by
          funext inp; simp [incCarryLE, cntFn, show k < n by omega]
        exact heq ▸ hand
      refine (hprev.comp hstep).mono Set.Subset.rfl ?_ le_rfl
      rintro _ ⟨j, rfl⟩
      by_cases hjk : j.1 < k + 1
      · exact Or.inl ⟨⟨j.1, hjk⟩, rfl⟩
      · have heq : j.1 = k + 1 := by omega
        exact Or.inr (Set.mem_singleton_iff.mpr (funext fun inp => by dsimp only; rw [heq]))
  let t1 : Set (BooleanFunction W) :=
    Set.range fun j : Fin (n + 1) => fun inp : BitString W => incCarryLE (cntFn inp) j.1
  let s1 := s0 ∪ t1
  -- Step 2: `incLE (cntFn inp)` (`4 * n` gates).
  let t2 : Set (BooleanFunction W) :=
    Set.range fun i : Fin n => fun inp : BitString W => incLE (cntFn inp) i
  have hinc : Synthesis Boolean.interpretation s1 t2 (4 * n) := by
    simpa [mul_comm] using Synthesis.family (I := Boolean.interpretation)
      (fun i : Fin n => fun inp : BitString W => incLE (cntFn inp) i)
      (fun _ => 4) fun i =>
        (Synthesis.of_mem (s := s1) (Or.inl (Or.inl ⟨⟨i.1, by omega⟩, rfl⟩))).xor
          (Synthesis.of_mem (s := s1) (Or.inr ⟨⟨i.1, by omega⟩, rfl⟩))
  let s2 := s1 ∪ t2
  -- Step 3: `decide (cntFn inp ∈ H)` (`S_H` gates).
  let t3 : Set (BooleanFunction W) := {fun inp : BitString W => decide (cntFn inp ∈ H)}
  have hmemH : Synthesis Boolean.interpretation s2 t3 S_H := by
    have hsyn := synthesis_of_circuit_oh (I := Boolean.interpretation) (s := s2) c_H
      (fun i inp => inp ⟨i.1, by omega⟩) (fun i => Or.inl (Or.inl (Or.inl ⟨⟨i.1, by omega⟩, rfl⟩)))
    rw [hc_H_sz] at hsyn
    refine hsyn.mono Set.Subset.rfl ?_ le_rfl
    rintro _ rfl
    exact ⟨0, funext fun inp => congrFun (hc_H (cntFn inp)) 0⟩
  let s3 := s2 ∪ t3
  -- Step 4: control signals (`≤ 10` gates).
  let stayFn : BooleanFunction W := fun inp => inp ⟨n + 1, by omega⟩ || incCarryLE (cntFn inp) n
  have hstay : Synthesis Boolean.interpretation s3 {stayFn} 1 :=
    (Synthesis.of_mem (s := s3) (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨n + 1, by omega⟩, rfl⟩))))).or
      (Synthesis.of_mem (s := s3) (Or.inl (Or.inl (Or.inr ⟨⟨n, by omega⟩, rfl⟩))))
  let s4 := s3 ∪ {stayFn}
  let nextDoneFn : BooleanFunction W := fun inp => inp ⟨n, by omega⟩ && stayFn inp
  have hnextDone : Synthesis Boolean.interpretation s4 {nextDoneFn} 1 :=
    (Synthesis.of_mem (s := s4) (by
      simp only [s4, s3, s2, s1, s0, Set.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨n, by omega⟩, rfl⟩)))))).and
      (Synthesis.of_mem (s := s4) (Or.inr rfl))
  let s5 := s4 ∪ {nextDoneFn}
  let notYFn : BooleanFunction W := fun inp => !(inp ⟨n + 3, by omega⟩)
  have hnotY : Synthesis Boolean.interpretation s5 {notYFn} 1 :=
    (Synthesis.of_mem (s := s5) (by
      simp only [s5, s4, s3, s2, s1, s0, Set.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨n + 3, by omega⟩, rfl⟩))))))).not
  let s6 := s5 ∪ {notYFn}
  let memNotYFn : BooleanFunction W := fun inp => decide (cntFn inp ∈ H) && notYFn inp
  have hmemNotY : Synthesis Boolean.interpretation s6 {memNotYFn} 1 :=
    (Synthesis.of_mem (s := s6) (Or.inl (Or.inl (Or.inl (Or.inr rfl))))).and
      (Synthesis.of_mem (s := s6) (Or.inr rfl))
  let s7 := s6 ∪ {memNotYFn}
  let innerLblFn : BooleanFunction W :=
    fun inp => if inp ⟨n + 1, by omega⟩ then inp ⟨n + 2, by omega⟩ else memNotYFn inp
  have hinnerLbl : Synthesis Boolean.interpretation s7 {innerLblFn} 4 :=
    synthesis_mux_oh (s := s7)
      (by
        simp only [s7, s6, s5, s4, s3, s2, s1, s0, Set.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨⟨n + 1, by omega⟩, rfl⟩))))))))
      (by
        simp only [s7, s6, s5, s4, s3, s2, s1, s0, Set.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨⟨n + 2, by omega⟩, rfl⟩))))))))
      (Or.inr rfl)
  let s8 := s7 ∪ {innerLblFn}
  let lblFn : BooleanFunction W := fun inp => inp ⟨n, by omega⟩ && innerLblFn inp
  have hlbl : Synthesis Boolean.interpretation s8 {lblFn} 1 :=
    (Synthesis.of_mem (s := s8) (by
      simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, Set.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        ⟨⟨n, by omega⟩, rfl⟩)))))))))).and
      (Synthesis.of_mem (s := s8) (Or.inr rfl))
  let s9 := s8 ∪ {lblFn}
  -- Step 5: `nextCnt i` for all `i : Fin n` (`5 * n` gates: mux + and per bit).
  let t10 : Set (BooleanFunction W) := Set.range fun i : Fin n => fun inp : BitString W =>
    inp ⟨n, by omega⟩ && if stayFn inp then inp ⟨i.1, by omega⟩ else incLE (cntFn inp) i
  have hnextCnt : Synthesis Boolean.interpretation s9 t10 (5 * n) := by
    simpa [mul_comm] using Synthesis.family (I := Boolean.interpretation)
      (fun i : Fin n => fun inp : BitString W =>
        inp ⟨n, by omega⟩ && if stayFn inp then inp ⟨i.1, by omega⟩ else incLE (cntFn inp) i)
      (fun _ => 5) fun i => by
        let muxFn : BooleanFunction W :=
          fun inp => if stayFn inp then inp ⟨i.1, by omega⟩ else incLE (cntFn inp) i
        have hm : Synthesis Boolean.interpretation s9 {muxFn} 4 :=
          synthesis_mux_oh (s := s9)
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
            (by
              simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Set.mem_union]
              exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
                (Or.inl ⟨⟨i.1, by omega⟩, rfl⟩))))))))))
            (by
              simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Set.mem_union]
              exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
                (Or.inr ⟨i, rfl⟩))))))))
        have ha : Synthesis Boolean.interpretation (s9 ∪ {muxFn})
            {fun inp => inp ⟨n, by omega⟩ && muxFn inp} 1 :=
          (Synthesis.of_mem (s := s9 ∪ {muxFn}) (by
            simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Set.mem_union]
            exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
              (Or.inl (Or.inl ⟨⟨n, by omega⟩, rfl⟩)))))))))))).and
            (Synthesis.of_mem (s := s9 ∪ {muxFn}) (Or.inr rfl))
        exact (hm.comp ha).mono Set.Subset.rfl Set.subset_union_right le_rfl
  -- Combine all steps via `Synthesis.comp`.
  have h01 := h0.comp (hcarries n le_rfl)
  have h02 := h01.comp (hinc.mono
    (by rintro f hf; dsimp only [s1, s0] at hf; simp only [Set.mem_union] at hf ⊢; tauto)
    Set.Subset.rfl le_rfl)
  have h03 := h02.comp (hmemH.mono
    (by rintro f hf; dsimp only [s2, s1, s0] at hf; simp only [Set.mem_union] at hf ⊢; tauto)
    Set.Subset.rfl le_rfl)
  have h04 := h03.comp (hstay.mono
    (by rintro f hf; dsimp only [s3, s2, s1, s0] at hf; simp only [Set.mem_union] at hf ⊢; tauto)
    Set.Subset.rfl le_rfl)
  have h05 := h04.comp (hnextDone.mono
    (by rintro f hf; dsimp only [s4, s3, s2, s1, s0] at hf
        simp only [Set.mem_union] at hf ⊢; tauto)
    Set.Subset.rfl le_rfl)
  have h06 := h05.comp (hnotY.mono
    (by rintro f hf; dsimp only [s5, s4, s3, s2, s1, s0] at hf
        simp only [Set.mem_union] at hf ⊢; tauto)
    Set.Subset.rfl le_rfl)
  have h07 := h06.comp (hmemNotY.mono
    (by rintro f hf; dsimp only [s6, s5, s4, s3, s2, s1, s0] at hf
        simp only [Set.mem_union] at hf ⊢; tauto)
    Set.Subset.rfl le_rfl)
  have h08 := h07.comp (hinnerLbl.mono
    (by rintro f hf; dsimp only [s7, s6, s5, s4, s3, s2, s1, s0] at hf
        simp only [Set.mem_union] at hf ⊢; tauto)
    Set.Subset.rfl le_rfl)
  have h09 := h08.comp (hlbl.mono
    (by rintro f hf; dsimp only [s8, s7, s6, s5, s4, s3, s2, s1, s0] at hf
        simp only [Set.mem_union] at hf ⊢; tauto)
    Set.Subset.rfl le_rfl)
  have hall := h09.comp (hnextCnt.mono
    (by rintro f hf; dsimp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] at hf
        simp only [Set.mem_union] at hf ⊢; tauto)
    Set.Subset.rfl le_rfl)
  have hsyn : Synthesis Boolean.interpretation (inputs W)
      (Set.range fun outIdx => fun inp => counterStepFn n H inp outIdx) (S_H + 12 * n + 20) := by
    refine hall.mono Set.Subset.rfl ?_ (by omega)
    rintro _ ⟨outIdx, rfl⟩
    dsimp only [counterStepFn]
    split_ifs with h1 h2 h3 h4 h5
    · exact Or.inr ⟨⟨outIdx.1, h1⟩, rfl⟩
    · simp only [Set.mem_union]; left; left; left; left; left; left; left; left; left; left
      exact Or.inr rfl
    · simp only [Set.mem_union]; left; left; left; left; left; right; rfl
    · simp only [Set.mem_union]; left; right; rfl
    · simp only [Set.mem_union]; left; right; rfl
    · exact Or.inr ⟨⟨outIdx.1 - (n + 4), by omega⟩, rfl⟩
  obtain ⟨c, hc, hsz⟩ := hsyn.exists_circuit_outputs
  exact (complexity_le_of_computes c hc).trans hsz

/-- Build the `CircuitAdversary n` realizing `counterStepFn n H`, with size
`≤ S_H + 13 * n + 23`, valid for `restrictClass H all` against EVERY learner `A`, and forcing
at least `|H|` mistakes against EVERY learner `A`. -/
theorem exists_counterAdversary {n : ℕ} (H : Finset (BitString n)) :
    ∃ adv : CircuitAdversary n,
      adv.size ≤ complexity Boolean.interpretation
        (single fun x : BitString n => decide (x ∈ H)) + 13 * n + 23 ∧
      ∀ A : OnlineLearner (BitString n) Bool,
        adv.ValidFor (restrictClass H (allBooleanFunctions n)) A ∧
        (H.card : ℕ∞) ≤ totalMistakes A adv := by
  classical
  obtain ⟨c, hc, hcsz⟩ := exists_computes_size_eq_complexity (I := Boolean.interpretation)
    (f := counterStepFn n H)
  let adv : CircuitAdversary n := { stateBits := n + 3, circuit := c }
  have hadv_st : adv.stateBits = n + 3 := rfl
  refine ⟨adv, ?_, fun A => ?_⟩
  · rw [CircuitAdversary.size_eq]
    change (n + 3) + c.size ≤ _
    rw [hcsz]
    have hle := complexity_counterStepFn_le n H
    omega
  · have hstep_eq : ∀ (st : BitString (n + 3)) (yPrev : Bool),
        adv.step st yPrev =
          let inp : BitString ((n + 3) + 1) :=
            fun i => if h : i.1 < n + 3 then st ⟨i.1, h⟩ else yPrev
          let out := counterStepFn n H inp
          (fun i => out ⟨i.1, by omega⟩, out ⟨n + 3, by omega⟩,
            fun j => out ⟨n + 3 + 1 + j.1, by omega⟩) := fun st yPrev => by
      simp only [CircuitAdversary.step_eq, adv, hc _]
    have hrun_inv : ∀ t : ℕ,
        let (st, x, hist) := adv.run A t
        st ⟨n, by rw [hadv_st]; omega⟩ = true ∧
        (∀ i : Fin n, st ⟨i.1, by rw [hadv_st]; omega⟩ = x i) ∧
        (t < 2 ^ n →
          bitsToNatLE x = t ∧ st ⟨n + 1, by rw [hadv_st]; omega⟩ = false ∧
          (∀ p ∈ hist, bitsToNatLE p.1 < t) ∧
          (∀ p ∈ hist, p.2 = true → p.1 ∈ H) ∧
          (∀ p ∈ hist, ∀ q ∈ hist, p.1 = q.1 → p.2 = q.2) ∧
          (Finset.univ.filter fun u : BitString n => u ∈ H ∧ bitsToNatLE u < t).card ≤
            mistakes A hist) ∧
        (2 ^ n ≤ t →
          bitsToNatLE x + 1 = 2 ^ n ∧ st ⟨n + 1, by rw [hadv_st]; omega⟩ = true ∧
          (st ⟨n + 2, by rw [hadv_st]; omega⟩ = true → x ∈ H) ∧
          (∀ p ∈ hist, p.2 = true → p.1 ∈ H) ∧
          (∀ p ∈ hist, p.1 = x → p.2 = st ⟨n + 2, by rw [hadv_st]; omega⟩) ∧
          (∀ p ∈ hist, ∀ q ∈ hist, p.1 = q.1 → p.2 = q.2) ∧
          H.card ≤ mistakes A hist) := by
      intro t
      induction t with
      | zero =>
        have hzero_inp : (fun i : Fin ((n + 3) + 1) =>
            if h : i.1 < n + 3 then false else false) = fun _ => false := by
          funext i; split_ifs <;> rfl
        simp only [CircuitAdversary.run_zero, hstep_eq, hzero_inp]
        have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
        have hx0 : (fun j : Fin n => counterStepFn n H (fun _ => false)
            ⟨n + 3 + 1 + j.1, by omega⟩) = (fun _ => false) := by
          funext j
          simp only [counterStepFn, show ¬ (n + 3 + 1 + j.1 < n) by omega, ↓reduceDIte,
            show n + 3 + 1 + j.1 ≠ n by omega, show n + 3 + 1 + j.1 ≠ n + 1 by omega,
            show n + 3 + 1 + j.1 ≠ n + 2 by omega, show n + 3 + 1 + j.1 ≠ n + 3 by omega,
            Bool.false_and]
        refine ⟨by simp [counterStepFn], fun i => ?_, fun _ => ?_, fun h => (by omega)⟩
        · simp only [counterStepFn, i.2, ↓reduceDIte, show ¬ (n + 3 + 1 + i.1 < n) by omega,
            show n + 3 + 1 + i.1 ≠ n by omega, show n + 3 + 1 + i.1 ≠ n + 1 by omega,
            show n + 3 + 1 + i.1 ≠ n + 2 by omega, show n + 3 + 1 + i.1 ≠ n + 3 by omega,
            Bool.false_and]
        · refine ⟨by rw [hx0]; exact bitsToNatLE_zero n, by simp [counterStepFn],
            by simp, by simp, by simp, by simp⟩
      | succ t ih =>
        rcases hrun_eq : adv.run A t with ⟨st, x, hist⟩
        rw [hrun_eq] at ih
        obtain ⟨hstart, hst_x, hlt_ih, hge_ih⟩ := ih
        have hcnt_eq : (fun i : Fin n =>
            (if h : i.1 < n + 3 then st ⟨i.1, by rw [hadv_st]; exact h⟩ else A hist x)) = x := by
          funext i
          rw [dite_eq_left (by omega : i.1 < n + 3)]
          exact hst_x i
        simp only [CircuitAdversary.run_succ, hrun_eq, hstep_eq]
        have hstart_in : (if h : n < n + 3 then st ⟨n, by rw [hadv_st]; exact h⟩ else A hist x) =
            true := by
          rw [dite_eq_left (by omega : n < n + 3)]
          exact hstart
        by_cases ht : t < 2 ^ n
        · obtain ⟨hx_val, hdone_f, hhist_lt, hhist_H, hhist_cons, hmist_ih⟩ := hlt_ih ht
          have hdone_in : (if h : n + 1 < n + 3 then st ⟨n + 1, by rw [hadv_st]; exact h⟩
              else A hist x) = false := by
            rw [dite_eq_left (by omega : n + 1 < n + 3)]
            exact hdone_f
          have hlbl_eq : (counterStepFn n H (fun i =>
              if h : i.1 < n + 3 then st ⟨i.1, by rw [hadv_st]; exact h⟩ else A hist x))
              ⟨n + 3, by omega⟩ = (decide (x ∈ H) && !(A hist x)) := by
            simp only [counterStepFn, show ¬ (n + 3 < n) by omega, ↓reduceDIte,
              show n + 3 ≠ n by omega, show n + 3 ≠ n + 1 by omega, show n + 3 ≠ n + 2 by omega,
              hstart_in, hdone_in, hcnt_eq, show ¬ (n + 3 < n + 3) by omega,
              Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          have hnot_in_hist : ∀ p ∈ hist, p.1 ≠ x := fun p hp heq => by
            have := hhist_lt p hp; rw [heq, hx_val] at this; omega
          have hcons_next : ∀ p ∈ hist ++ [(x, decide (x ∈ H) && !(A hist x))],
              ∀ q ∈ hist ++ [(x, decide (x ∈ H) && !(A hist x))], p.1 = q.1 → p.2 = q.2 := by
            intro p hp q hq hpq
            simp only [List.mem_append, List.mem_singleton] at hp hq
            rcases hp with hp | rfl <;> rcases hq with hq | rfl
            · exact hhist_cons p hp q hq hpq
            · exact (hnot_in_hist p hp hpq).elim
            · exact (hnot_in_hist q hq hpq.symm).elim
            · rfl
          have hH_next : ∀ p ∈ hist ++ [(x, decide (x ∈ H) && !(A hist x))],
              p.2 = true → p.1 ∈ H := by
            intro p hp hp2
            simp only [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact hhist_H p hp hp2
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hp2
              exact hp2.1
          have hmist_next :
              (Finset.univ.filter fun u : BitString n => u ∈ H ∧ bitsToNatLE u < t + 1).card ≤
              mistakes A (hist ++ [(x, decide (x ∈ H) && !(A hist x))]) := by
            rw [mistakes_append_singleton]
            by_cases hxH : x ∈ H
            · have hne : A hist x ≠ (decide (x ∈ H) && !(A hist x)) := by
                cases A hist x <;> simp [hxH]
              rw [ite_eq_right hne]
              have hset : (Finset.univ.filter fun u : BitString n => u ∈ H ∧
                bitsToNatLE u < t + 1) =
                  insert x (Finset.univ.filter fun u : BitString n => u ∈ H ∧
                    bitsToNatLE u < t) := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨huH, hult⟩
                  by_cases hlt' : bitsToNatLE u < t
                  · exact Or.inr ⟨huH, hlt'⟩
                  · exact Or.inl (bitsToNatLE_injective (by omega))
                · rintro (rfl | ⟨huH, hult⟩)
                  · exact ⟨hxH, by omega⟩
                  · exact ⟨huH, by omega⟩
              rw [hset, Finset.card_insert_of_notMem (by simp [hx_val])]
              omega
            · have hset : (Finset.univ.filter fun u : BitString n => u ∈ H ∧
              bitsToNatLE u < t + 1) =
                  Finset.univ.filter fun u : BitString n => u ∈ H ∧ bitsToNatLE u < t := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨huH, hult⟩
                  refine ⟨huH, ?_⟩
                  by_contra hge
                  have heq : u = x := bitsToNatLE_injective (by omega)
                  exact hxH (heq ▸ huH)
                · rintro ⟨huH, hult⟩; exact ⟨huH, by omega⟩
              rw [hset]
              split_ifs <;> omega
          by_cases hmax : t + 1 < 2 ^ n
          · -- Not at max yet: `atMax = false`, `nextCnt = incLE x`, `nextDone = false`.
            have hatmax_f : incCarryLE x n = false := by
              cases h : incCarryLE x n
              · rfl
              · have := (incCarryLE_n_iff x).mp h; omega
            have hnext_x : (fun j : Fin n => (counterStepFn n H (fun i =>
                if h : i.1 < n + 3 then st ⟨i.1, by rw [hadv_st]; exact h⟩ else A hist x))
                ⟨n + 3 + 1 + j.1, by omega⟩) = incLE x := by
              funext j
              simp only [counterStepFn, show ¬ (n + 3 + 1 + j.1 < n) by omega, ↓reduceDIte,
                show n + 3 + 1 + j.1 ≠ n by omega, show n + 3 + 1 + j.1 ≠ n + 1 by omega,
                show n + 3 + 1 + j.1 ≠ n + 2 by omega, show n + 3 + 1 + j.1 ≠ n + 3 by omega,
                hstart_in, hdone_in, hcnt_eq, hatmax_f, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte, Bool.true_and,
                show n + 3 + 1 + j.1 - (n + 4) = j.1 by omega]
            refine ⟨by simp [counterStepFn], fun i => ?_, fun _ => ?_, fun h => (by omega)⟩
            · simp only [counterStepFn, i.2, ↓reduceDIte, show ¬ (n + 3 + 1 + i.1 < n) by omega,
                show n + 3 + 1 + i.1 ≠ n by omega, show n + 3 + 1 + i.1 ≠ n + 1 by omega,
                show n + 3 + 1 + i.1 ≠ n + 2 by omega, show n + 3 + 1 + i.1 ≠ n + 3 by omega,
                show n + 3 + 1 + i.1 - (n + 4) = i.1 by omega]
            · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hnext_x, bitsToNatLE_incLE, hx_val, Nat.mod_eq_of_lt hmax]
              · simp [counterStepFn, hstart, hdone_f, hcnt_eq, hatmax_f]
              · intro p hp
                simp only [List.mem_append, List.mem_singleton] at hp
                rcases hp with hp | rfl
                · exact (hhist_lt p hp).trans (Nat.lt_succ_self t)
                · simp [hx_val]
              · rw [hlbl_eq]; exact hH_next
              · rw [hlbl_eq]; exact hcons_next
              · rw [hlbl_eq]; exact hmist_next
          · -- Reached max: `t + 1 = 2^n`, `atMax = true`, `nextCnt = x`, `nextDone = true`.
            have ht_eq : t + 1 = 2 ^ n := by omega
            have hatmax_t : incCarryLE x n = true := (incCarryLE_n_iff x).mpr (by omega)
            have hnext_x : (fun j : Fin n => (counterStepFn n H (fun i =>
                if h : i.1 < n + 3 then st ⟨i.1, by rw [hadv_st]; exact h⟩ else A hist x))
                ⟨n + 3 + 1 + j.1, by omega⟩) = x := by
              funext j
              simp only [counterStepFn, show ¬ (n + 3 + 1 + j.1 < n) by omega, ↓reduceDIte,
                show n + 3 + 1 + j.1 ≠ n by omega, show n + 3 + 1 + j.1 ≠ n + 1 by omega,
                show n + 3 + 1 + j.1 ≠ n + 2 by omega, show n + 3 + 1 + j.1 ≠ n + 3 by omega,
                hstart_in, hdone_in, hcnt_eq, hatmax_t, Bool.or_true, ↓reduceIte,
                Bool.true_and, show n + 3 + 1 + j.1 - (n + 4) = j.1 by omega]
              rw [dite_eq_left (by omega : j.1 < n + 3)]
              exact hst_x j
            refine ⟨by simp [counterStepFn], fun i => ?_, fun h => (by omega), fun _ => ?_⟩
            · simp only [counterStepFn, i.2, ↓reduceDIte, show ¬ (n + 3 + 1 + i.1 < n) by omega,
                show n + 3 + 1 + i.1 ≠ n by omega, show n + 3 + 1 + i.1 ≠ n + 1 by omega,
                show n + 3 + 1 + i.1 ≠ n + 2 by omega, show n + 3 + 1 + i.1 ≠ n + 3 by omega,
                show n + 3 + 1 + i.1 - (n + 4) = i.1 by omega]
            · refine ⟨by rw [hnext_x]; omega,
                by simp [counterStepFn, hstart, hdone_f, hcnt_eq, hatmax_t], ?_,
                by rw [hlbl_eq]; exact hH_next, ?_, by rw [hlbl_eq]; exact hcons_next, ?_⟩
              · intro htrue
                rw [hnext_x]
                simp only [counterStepFn, show ¬ (n + 2 < n) by omega, ↓reduceDIte,
                  show n + 2 ≠ n by omega, show n + 2 ≠ n + 1 by omega,
                  hstart_in, hdone_in, hcnt_eq, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                  Bool.and_eq_true, decide_eq_true_eq] at htrue
                exact htrue.1
              · intro p hp hpx
                rw [hnext_x] at hpx
                rw [hlbl_eq] at hp
                simp only [List.mem_append, List.mem_singleton] at hp
                rcases hp with hp | rfl
                · exact (hnot_in_hist p hp hpx).elim
                · simp only [counterStepFn, show ¬ (n + 2 < n) by omega, ↓reduceDIte,
                    show n + 2 ≠ n by omega, show n + 2 ≠ n + 1 by omega,
                    hstart_in, hdone_in, hcnt_eq, show ¬ (n + 3 < n + 3) by omega,
                    Bool.true_and, Bool.false_eq_true, ↓reduceIte]
              · rw [hlbl_eq]
                have hfilt_eq : (Finset.univ.filter fun u : BitString n =>
                    u ∈ H ∧ bitsToNatLE u < t + 1) = H := by
                  ext u
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
                  intro _; rw [ht_eq]; exact bitsToNatLE_lt u
                rwa [hfilt_eq] at hmist_next
        · -- Already done (`2^n ≤ t`): stays at `x` and outputs `lastLbl` consistently.
          push Not at ht
          obtain ⟨hx_max, hdone_t, hlast_H, hhist_H, hhist_x, hhist_cons, hmist_ih⟩ := hge_ih ht
          have hdone_in : (if h : n + 1 < n + 3 then st ⟨n + 1, by rw [hadv_st]; exact h⟩
              else A hist x) = true := by
            rw [dite_eq_left (by omega : n + 1 < n + 3)]
            exact hdone_t
          have hlbl_eq : (counterStepFn n H (fun i =>
              if h : i.1 < n + 3 then st ⟨i.1, by rw [hadv_st]; exact h⟩ else A hist x))
              ⟨n + 3, by omega⟩ = st ⟨n + 2, by rw [hadv_st]; omega⟩ := by
            simp [counterStepFn, hstart, hdone_t]
          have hnext_last : (counterStepFn n H (fun i =>
              if h : i.1 < n + 3 then st ⟨i.1, by rw [hadv_st]; exact h⟩ else A hist x))
              ⟨n + 2, by omega⟩ = st ⟨n + 2, by rw [hadv_st]; omega⟩ := by
            simp [counterStepFn, hstart, hdone_t]
          have hnext_x : (fun j : Fin n => (counterStepFn n H (fun i =>
              if h : i.1 < n + 3 then st ⟨i.1, by rw [hadv_st]; exact h⟩ else A hist x))
              ⟨n + 3 + 1 + j.1, by omega⟩) = x := by
            funext j
            simp only [counterStepFn, show ¬ (n + 3 + 1 + j.1 < n) by omega, ↓reduceDIte,
              show n + 3 + 1 + j.1 ≠ n by omega, show n + 3 + 1 + j.1 ≠ n + 1 by omega,
              show n + 3 + 1 + j.1 ≠ n + 2 by omega, show n + 3 + 1 + j.1 ≠ n + 3 by omega,
              hstart_in, hdone_in, hcnt_eq, Bool.true_or, ↓reduceIte, Bool.true_and,
              show n + 3 + 1 + j.1 - (n + 4) = j.1 by omega]
            rw [dite_eq_left (by omega : j.1 < n + 3)]
            exact hst_x j
          refine ⟨by simp [counterStepFn], fun i => ?_, fun h => (by omega), fun _ => ?_⟩
          · simp only [counterStepFn, i.2, ↓reduceDIte, show ¬ (n + 3 + 1 + i.1 < n) by omega,
              show n + 3 + 1 + i.1 ≠ n by omega, show n + 3 + 1 + i.1 ≠ n + 1 by omega,
              show n + 3 + 1 + i.1 ≠ n + 2 by omega, show n + 3 + 1 + i.1 ≠ n + 3 by omega,
              show n + 3 + 1 + i.1 - (n + 4) = i.1 by omega]
          · refine ⟨by rw [hnext_x]; exact hx_max,
              by simp [counterStepFn, hstart, hdone_t],
              by rw [hnext_last, hnext_x]; exact hlast_H,
              ?_, ?_, ?_, ?_⟩
            · intro p hp hp2
              rw [hlbl_eq] at hp
              simp only [List.mem_append, List.mem_singleton] at hp
              rcases hp with hp | rfl
              · exact hhist_H p hp hp2
              · exact hlast_H hp2
            · intro p hp hpx
              rw [hnext_x] at hpx
              rw [hlbl_eq] at hp
              rw [hnext_last]
              simp only [List.mem_append, List.mem_singleton] at hp
              rcases hp with hp | rfl
              · exact hhist_x p hp hpx
              · rfl
            · intro p hp q hq hpq
              rw [hlbl_eq] at hp hq
              simp only [List.mem_append, List.mem_singleton] at hp hq
              rcases hp with hp | rfl <;> rcases hq with hq | rfl
              · exact hhist_cons p hp q hq hpq
              · exact hhist_x p hp hpq
              · exact (hhist_x q hq hpq.symm).symm
              · rfl
            · rw [hlbl_eq, mistakes_append_singleton]
              split_ifs <;> omega
    -- Deduce both `ValidFor` and `H.card ≤ totalMistakes A adv` from `hrun_inv`.
    constructor
    · intro T
      have hinv := hrun_inv T
      rcases hrun_eq : adv.run A T with ⟨st, x, hist⟩
      rw [hrun_eq] at hinv
      have hH : ∀ p ∈ hist, p.2 = true → p.1 ∈ H := by
        by_cases hT : T < 2 ^ n
        · exact (hinv.2.2.1 hT).2.2.2.1
        · exact (hinv.2.2.2 (by omega)).2.2.2.1
      have hcons : ∀ p ∈ hist, ∀ q ∈ hist, p.1 = q.1 → p.2 = q.2 := by
        by_cases hT : T < 2 ^ n
        · exact (hinv.2.2.1 hT).2.2.2.2.1
        · exact (hinv.2.2.2 (by omega)).2.2.2.2.2.1
      let f : BooleanFunction n := fun u => decide ((u, true) ∈ hist)
      refine ⟨restrictFn H f, mem_restrictClass.mpr ⟨f, trivial, rfl⟩, fun p hp => ?_⟩
      have hp' : p ∈ hist := by rwa [CircuitAdversary.transcript_eq, hrun_eq] at hp
      cases hp2 : p.2 with
      | true =>
        have hpH : p.1 ∈ H := hH p hp' hp2
        have hpeq : p = (p.1, true) := Prod.ext rfl hp2
        simp [hpH, f, hpeq ▸ hp']
      | false =>
        by_cases hpH : p.1 ∈ H
        · simp only [restrictFn_of_mem hpH, f, decide_eq_false_iff_not]
          intro hmem
          have heq := hcons (p.1, true) hmem p hp' rfl
          simp [hp2] at heq
        · simp [hpH]
    · rw [totalMistakes_eq_iSup]
      refine le_trans ?_ (le_iSup (fun T => (mistakes A (adv.transcript A T) : ℕ∞)) (2 ^ n))
      have hinv := (hrun_inv (2 ^ n)).2.2.2 le_rfl
      rw [CircuitAdversary.transcript_eq]
      exact_mod_cast hinv.2.2.2.2.2.2

/-! ### Theorem `thm:thm3-online` (`online.tex:142-200`) -/

/-- **Theorem `thm:thm3-online`** (`online.tex:142-200`): there exist universal constants `C_S, C_k`
such that for every `n ≥ 3` and every `s ≥ n`, there exists a concept class `C` on `{0, 1}^n`
such that:
1. There is a `CircuitAdversary` `adv_S` of size `≤ C_S * s * n * (Nat.clog 2 (s + 2) + 1) ^ 2`
   that is valid for `C` against every learner `A` and forces at least `2 ^ n / 4` mistakes.
2. Letting `k = C_k * s * (Nat.clog 2 (s + 2) + 1)`, every valid size-`s'` `CircuitAdversary`
   (`n ≤ s' ≤ s`) suffers at most `k` total mistakes against `defaultZeroLearner n k`. -/
theorem thm_thm3_online :
    ∃ (C_S C_k : ℕ), 1 ≤ C_S ∧ 1 ≤ C_k ∧
      ∀ {n s : ℕ}, 3 ≤ n → n ≤ s →
        let k := C_k * s * (Nat.clog 2 (s + 2) + 1)
        ∃ C : ConceptClass (BitString n) Bool,
          (∃ adv_S : CircuitAdversary n,
            adv_S.size ≤ C_S * s * n * (Nat.clog 2 (s + 2) + 1) ^ 2 ∧
            ∀ A : OnlineLearner (BitString n) Bool,
              adv_S.ValidFor C A ∧ ((2 ^ n / 4 : ℕ) : ℕ∞) ≤ totalMistakes A adv_S) ∧
          (∀ adv : CircuitAdversary n, adv.size ≤ s →
            adv.ValidFor C (defaultZeroLearner n k) →
            totalMistakes (defaultZeroLearner n k) adv ≤ (k : ℕ∞)) := by
  classical
  obtain ⟨C_prg, hC_prg, hprg⟩ := exists_explicit_dwise_biased_prg
  refine ⟨200 * C_prg + 40, 40, by omega, by omega, fun {n s} hn hns => ?_⟩
  intro k
  have hs1 : 1 ≤ s := by omega
  have hlog_ge1 : 1 ≤ Nat.clog 2 (s + 2) :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega : 2 ^ 0 < s + 2)
  have hL_ge : (1 : ℝ) ≤ Real.log ((s : ℝ) + 2) := by
    have h6 : Real.log ((5 / 6 : ℝ) ^ 6) ≤ -1 := by
      rw [Real.log_pow]
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 6)
      linarith
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      have hle : (3 : ℝ)⁻¹ ≤ (5 / 6 : ℝ) ^ 6 := by norm_num
      have := Real.log_le_log (by positivity) hle
      rw [Real.log_inv] at this; linarith
    have hs_r : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    exact h3.trans (Real.log_le_log (by norm_num) (by linarith))
  have hclog_le_log : ((Nat.clog 2 (s + 2) + 1 : ℕ) : ℝ) ≤ 5 * Real.log ((s : ℝ) + 2) := by
    have hlt_pow : 2 ^ (Nat.clog 2 (s + 2) - 1) < s + 2 :=
      Nat.pow_pred_clog_lt_self 2 (by omega : 1 < s + 2)
    have hlt_r : (2 : ℝ) ^ (Nat.clog 2 (s + 2) - 1) < (s : ℝ) + 2 := by exact_mod_cast hlt_pow
    have hlog_lt := Real.log_lt_log (by positivity) hlt_r
    rw [Real.log_pow] at hlog_lt
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
      rw [Real.log_inv] at h; linarith
    have hcast : ((Nat.clog 2 (s + 2) - 1 : ℕ) : ℝ) = (Nat.clog 2 (s + 2) : ℝ) - 1 := by
      rw [Nat.cast_sub hlog_ge1, Nat.cast_one]
    have hclog_ge1 : (1 : ℝ) ≤ (Nat.clog 2 (s + 2) : ℝ) := by exact_mod_cast hlog_ge1
    rw [hcast] at hlog_lt
    push_cast
    nlinarith
  have hd_le : (k : ℝ) ≤ (200 : ℝ) * (s : ℝ) * Real.log ((s : ℝ) + 2) := by
    dsimp only [k]
    push_cast at hclog_le_log ⊢
    nlinarith
  have hd_ge2 : 2 ≤ k := by dsimp only [k]; nlinarith
  obtain ⟨μ, hind, hbias, hsupp⟩ :=
    hprg (n := n) (t := s) (d := k) (r := 1) (c_d := 200) (by omega) hns (by omega) (by omega)
      (by omega) hd_le
  have hbias_half : IsDeltaBiased (1 / 2) μ := by
    simpa [zpow_neg, zpow_one] using hbias
  -- Event 1: `cor_cantelli` gives `Pr[|(setOfIndicator ω)| ≥ 2^n / 4] ≥ 1 / 5`.
  have hlarge : (1 / 5 : ℝ) ≤
      (μ.toOuterMeasure {ω | (2 ^ n / 4 : ℕ) ≤ (setOfIndicator ω).card}).toReal := by
    have hinv_le : (2 : ℝ) ^ (-(n : ℤ)) ≤ (1 / 2 : ℝ) := by
      rw [zpow_neg, zpow_natCast, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
      have : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_right two_pos hn)
      exact_mod_cast this
    have hcant := cor_cantelli (n := n) (d := k) (δ := 1 / 2) (μ := μ) hd_ge2 hinv_le
      hind hbias_half
    have hsub : {ω : BitString n →
      Bool | (1 / 2 : ℝ) * (2 : ℝ) ^ n / 2 < ((setOfIndicator ω).card : ℝ)} ⊆
        {ω : BitString n → Bool | (2 ^ n / 4 : ℕ) ≤ (setOfIndicator ω).card} := by
      intro ω hω
      change (1 / 2 : ℝ) * (2 : ℝ) ^ n / 2 < ((setOfIndicator ω).card : ℝ) at hω
      have hdiv : ((2 ^ n / 4 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n / 4 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self (2 ^ n) 4
      have hlt : ((2 ^ n / 4 : ℕ) : ℝ) < ((setOfIndicator ω).card : ℝ) := by linarith
      exact Nat.le_of_lt (Nat.cast_lt.mp hlt)
    exact hcant.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub)
  -- Event 2: bad event for size-`s` adversaries (`|T_Adv| > k`), prob `≤ 1 / 10`.
  let bad : Set (BitString n → Bool) :=
    {ω | ∃ adv : CircuitAdversary n, adv.size ≤ s ∧
      k < (adversaryPosSet adv (defaultZeroLearner n k)).card ∧
      adversaryPosSet adv (defaultZeroLearner n k) ⊆ setOfIndicator ω}
  have hbad_le : (μ.toOuterMeasure bad).toReal ≤ 1 / 10 := by
    obtain ⟨F, hFcard, hFcov⟩ := card_circuitAdversary_le n s
    let Fbig := F.filter fun adv => k < (adversaryPosSet adv (defaultZeroLearner n k)).card
    have hsub : bad ⊆ ⋃ adv ∈ Fbig,
        {ω | adversaryPosSet adv (defaultZeroLearner n k) ⊆ setOfIndicator ω} := by
      intro ω ⟨adv, hadv_sz, hadv_big, hadv_sub⟩
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hFcov adv hadv_sz, hadv_big⟩) hadv_sub
    refine ((Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub).trans
      (outerMeasure_biUnion_finset_le_oh μ Fbig _)).trans ?_
    have heach : ∀ adv ∈ Fbig,
        (μ.toOuterMeasure
          {ω | adversaryPosSet adv (defaultZeroLearner n k) ⊆ setOfIndicator ω}).toReal ≤
          (1 / 2 : ℝ) ^ k := by
      intro adv hadv
      have hgt := (Finset.mem_filter.mp hadv).2
      refine (prob_subset_dwise_half hind hbias_half _).trans ?_
      have hmin : min (adversaryPosSet adv (defaultZeroLearner n k)).card k = k :=
        min_eq_right (by omega)
      rw [hmin]
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : Fbig.card ≤
      (s + 1) ^ 2 * (5 * (2 * s + 1) ^ 2) ^ s * (2 * s + 1) ^ (s + 1 + n) :=
      (Finset.card_filter_le _ _).trans hFcard
    let L := Nat.clog 2 (s + 2) + 1
    have h2L : s + 2 ≤ 2 ^ (L - 1) := Nat.le_pow_clog (by norm_num) (s + 2)
    have hL_ge2 : 2 ≤ L := by omega
    have h2s1_le : 2 * s + 1 ≤ 2 ^ L := by
      calc 2 * s + 1 ≤ 2 * (s + 2) := by omega
        _ ≤ 2 * 2 ^ (L - 1) := Nat.mul_le_mul_left 2 h2L
        _ = 2 ^ L := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hFbig_pow : Fbig.card * 10 ≤ 2 ^ k := by
      have h1 : (s + 1) ^ 2 * 10 ≤ (2 ^ L) ^ 4 := by
        have hs1_le : s + 1 ≤ 2 ^ L := le_trans (by omega) h2s1_le
        have h10_le : 10 ≤ (2 ^ L) ^ 2 := by
          have : 4 ≤ 2 ^ L := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right two_pos hL_ge2)
          nlinarith
        calc (s + 1) ^ 2 * 10 ≤ (2 ^ L) ^ 2 * (2 ^ L) ^ 2 :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hs1_le 2) h10_le
          _ = (2 ^ L) ^ 4 := by ring
      have h2 : (5 * (2 * s + 1) ^ 2) ^ s ≤ 2 ^ (3 * s + 2 * s * L) := by
        calc (5 * (2 * s + 1) ^ 2) ^ s
            ≤ (2 ^ 3 * (2 ^ L) ^ 2) ^ s :=
              Nat.pow_le_pow_left (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left h2s1_le 2)) s
          _ = 2 ^ (3 * s + 2 * s * L) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      have h3 : (2 * s + 1) ^ (s + 1 + n) ≤ 2 ^ ((2 * s + 1) * L) := by
        calc (2 * s + 1) ^ (s + 1 + n)
            ≤ (2 ^ L) ^ (s + 1 + n) := Nat.pow_le_pow_left h2s1_le _
          _ ≤ (2 ^ L) ^ (2 * s + 1) := Nat.pow_le_pow_right (by positivity) (by omega)
          _ = 2 ^ ((2 * s + 1) * L) := by rw [← pow_mul]; congr 1; ring
      calc Fbig.card * 10
          ≤ ((s + 1) ^ 2 * (5 * (2 * s + 1) ^ 2) ^ s * (2 * s + 1) ^ (s + 1 + n)) * 10 :=
            Nat.mul_le_mul_right 10 hcard_le
        _ = ((s + 1) ^ 2 * 10) * (5 * (2 * s + 1) ^ 2) ^ s * (2 * s + 1) ^ (s + 1 + n) := by ring
        _ ≤ (2 ^ L) ^ 4 * 2 ^ (3 * s + 2 * s * L) * 2 ^ ((2 * s + 1) * L) :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        _ = 2 ^ (4 * L + (3 * s + 2 * s * L) + (2 * s + 1) * L) := by
            rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
        _ ≤ 2 ^ k := by
            refine Nat.pow_le_pow_right two_pos ?_
            dsimp only [k, L]
            nlinarith
    have hreal : (Fbig.card : ℝ) * 10 ≤ (2 : ℝ) ^ k := by exact_mod_cast hFbig_pow
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- Pick `ω ∈ μ.support` with `|(setOfIndicator ω)| ≥ 2^n / 4` and `ω ∉ bad`.
  have hex : ∃ ω ∈ μ.support, (2 ^ n / 4 : ℕ) ≤ (setOfIndicator ω).card ∧ ω ∉ bad := by
    by_contra hall
    push Not at hall
    have hsub : {ω | (2 ^ n / 4 : ℕ) ≤ (setOfIndicator ω).card} ∩ μ.support ⊆ bad :=
      fun ω ⟨h1, h2⟩ => hall ω h2 h1
    have hsupp_eq : (μ.toOuterMeasure {ω | (2 ^ n / 4 : ℕ) ≤ (setOfIndicator ω).card}).toReal =
        (μ.toOuterMeasure ({ω | (2 ^ n / 4 : ℕ) ≤
          (setOfIndicator ω).card} ∩ μ.support)).toReal := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      congr 1
      refine tsum_congr fun ω => ?_
      by_cases h1 : (2 ^ n / 4 : ℕ) ≤ (setOfIndicator ω).card
      · by_cases h2 : ω ∈ μ.support
        · simp [Set.indicator, h1, h2]
        · rw [PMF.mem_support_iff, not_not] at h2
          simp [Set.indicator, h1, h2]
      · simp [Set.indicator, h1]
    have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub
    linarith
  obtain ⟨ω, hω_supp, hω_large, hω_good⟩ := hex
  let H := setOfIndicator ω
  let C := restrictClass H (allBooleanFunctions n)
  obtain ⟨adv_S, hadv_S_sz, hadv_S_spec⟩ := exists_counterAdversary H
  refine ⟨C, ⟨adv_S, ?_, fun A => ?_⟩, ?_⟩
  · have hcomp_H_r : (complexity Boolean.interpretation
        (single fun x : BitString n => decide (x ∈ H)) : ℝ) ≤
        (C_prg : ℝ) * (200 : ℝ) * (s : ℝ) * (n : ℝ) * (Real.log ((s : ℝ) + 2)) ^ 2 := by
      have hω_comp := hsupp ω hω_supp
      have heq : (fun x : BitString n => decide (x ∈ H)) = ω := by
        funext x; simp [H, mem_setOfIndicator]
      rw [heq]
      exact hω_comp
    have hlog_le_clog : Real.log ((s : ℝ) + 2) ≤ ((Nat.clog 2 (s + 2) + 1 : ℕ) : ℝ) := by
      have h2pow : ((s : ℝ) + 2) ≤ (2 : ℝ) ^ Nat.clog 2 (s + 2) := by
        exact_mod_cast Nat.le_pow_clog (by norm_num) (s + 2)
      calc Real.log ((s : ℝ) + 2)
          ≤ Real.log ((2 : ℝ) ^ Nat.clog 2 (s + 2)) := Real.log_le_log (by positivity) h2pow
        _ = (Nat.clog 2 (s + 2) : ℝ) * Real.log 2 := Real.log_pow 2 _
        _ ≤ (Nat.clog 2 (s + 2) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left
              (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
              (Nat.cast_nonneg _)
        _ ≤ ((Nat.clog 2 (s + 2) + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcomp_H_nat : complexity Boolean.interpretation
        (single fun x : BitString n => decide (x ∈ H)) ≤
        200 * C_prg * s * n * (Nat.clog 2 (s + 2) + 1) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log ((s : ℝ) + 2) := by linarith
      have hsq : (Real.log ((s : ℝ) + 2)) ^ 2 ≤ ((Nat.clog 2 (s + 2) + 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_le_clog 2
      have hbd : (complexity Boolean.interpretation
          (single fun x : BitString n => decide (x ∈ H)) : ℝ) ≤
          ((200 * C_prg * s * n * (Nat.clog 2 (s + 2) + 1) ^ 2 : ℕ) : ℝ) := by
        refine hcomp_H_r.trans ?_
        push_cast at hsq ⊢
        have := mul_le_mul_of_nonneg_left hsq
          (by positivity : (0 : ℝ) ≤ (C_prg : ℝ) * 200 * (s : ℝ) * (n : ℝ))
        linarith
      exact_mod_cast hbd
    have hL2 : 4 ≤ (Nat.clog 2 (s + 2) + 1) ^ 2 := by nlinarith
    have hsn : 3 * n ≤ s * n := Nat.mul_le_mul_right n (by omega)
    have hsnL : 12 * n ≤ s * n * (Nat.clog 2 (s + 2) + 1) ^ 2 := by nlinarith
    have h13 : 13 * n + 23 ≤ 40 * s * n * (Nat.clog 2 (s + 2) + 1) ^ 2 := by nlinarith
    have htot : 200 * C_prg * s * n * (Nat.clog 2 (s + 2) + 1) ^ 2 +
        40 * s * n * (Nat.clog 2 (s + 2) + 1) ^ 2 =
        (200 * C_prg + 40) * s * n * (Nat.clog 2 (s + 2) + 1) ^ 2 := by ring
    omega
  · obtain ⟨hval, hmist⟩ := hadv_S_spec A
    exact ⟨hval, (by exact_mod_cast hω_large : ((2 ^ n / 4 : ℕ) : ℕ∞) ≤ (H.card : ℕ∞)).trans hmist⟩
  · intro adv hadv_sz hvalid
    have hcard_le : (adversaryPosSet adv (defaultZeroLearner n k)).card ≤ k := by
      by_contra hgt
      push Not at hgt
      exact hω_good ⟨adv, hadv_sz, hgt, adversaryPosSet_subset_of_validFor hvalid⟩
    exact totalMistakes_defaultZeroLearner_le hvalid hcard_le

end Papers.arxiv_2512_01276
