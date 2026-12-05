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
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Probabilistic.PPT
public import Papers.arxiv_2512_01276.Defs

import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Boolean.PPoly
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Computability.Complexity.AcceptCount
import CslibFrontier.Computability.Complexity.Classes.FPAUS
import CslibFrontier.Computability.Complexity.Classes.FPAUS.OfFPRAS
import CslibFrontier.Computability.Complexity.Classes.FPAUS.Sampler
import CslibFrontier.Computability.Complexity.Classes.FPAUS.SelfReducible
import CslibFrontier.Computability.Complexity.Classes.FPRAS
import CslibFrontier.Computability.Complexity.Classes.SharpP
import CslibFrontier.Computability.Complexity.Classes.SharpP.ApproximateCounting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Evasive Sets Imply `P ≠ NP` (`arXiv:2512.01276`, Section 6.1)

This module formalizes Section 6.1 (`Hardness.tex:51-92`):

- `fact_approx_sampling_NP_oracle` (`Hardness.tex:61-67`, Jerrum–Valiant–Vazirani under `NP ⊆ P`):
  assuming `∀ {β} (encB), NP encB ⊆ P encB`, there exists a strict probabilistic polynomial-time
  algorithm `S` that, given a single-output De Morgan circuit `φ`, outputs `some (List.ofFn x)`
  for each accepting assignment `x` of `φ` with probability in `[0.9 / |φ⁻¹(1)|, 1.1 / |φ⁻¹(1)|]`.
- `claim_hard_to_prove` (`Hardness.tex:56-59`): `ExplicitEvasiveConjecture` implies
  `¬ (∀ {β} (encB), NP encB ⊆ P encB)` (i.e., `P ≠ NP`).
-/

public section

namespace Papers.arxiv_2512_01276

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM
open scoped BigOperators ENNReal

/-! ### Self-Reducible Witness Family for Circuit Satisfiability -/

/-- A circuit prefix instance `(c, (rem, pref))`: a single-output De Morgan circuit `c`, a fixed
prefix `pref` of input bits, and `rem` remaining bits to assign. -/
private abbrev CircuitPrefix : Type :=
  (Σ n, Circuit Boolean.signature n 1) × (ℕ × List Bool)

/-- Encoding of `CircuitPrefix`: circuit encoding, then unary `rem` (framed), then raw `pref`.
Because `frame (encUnary rem)` has length `2 * rem + 1`, decrementing `rem` by 1 and appending one
bit to `pref` strictly decreases the total encoded length by 1. -/
private abbrev encCP : CircuitPrefix ↪ List Bool :=
  encPair (Boolean.encCircuit 1) (encPair encUnary encBits)

/-- Satisfying suffix bitstrings of length `rem` extending `pref` for circuit `c`. -/
private def prefixWitnessSet (x : CircuitPrefix) : Finset (List Bool) :=
  ((Finset.univ : Finset (BitString x.2.1)).filter fun w =>
    x.2.2.length + x.2.1 = x.1.1 ∧
    x.1.2.eval Boolean.interpretation
      (BitString.ofList x.1.1 (x.2.2 ++ List.ofFn w)) 0 = true).image List.ofFn

private theorem mem_prefixWitnessSet {x : CircuitPrefix} {w : List Bool} :
    w ∈ prefixWitnessSet x ↔
      w.length = x.2.1 ∧ x.2.2.length + x.2.1 = x.1.1 ∧
      x.1.2.eval Boolean.interpretation (BitString.ofList x.1.1 (x.2.2 ++ w)) 0 = true := by
  simp only [prefixWitnessSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, ⟨hlen, heval⟩, rfl⟩
    exact ⟨List.length_ofFn, hlen, heval⟩
  · rintro ⟨hwlen, hlen, heval⟩
    refine ⟨fun i : Fin x.2.1 => w[i.1]'(hwlen.symm ▸ i.2), ?_, ?_⟩
    · have hof : List.ofFn (fun i : Fin x.2.1 => w[i.1]'(hwlen.symm ▸ i.2)) = w := by
        refine List.ext_getElem (by simp [hwlen]) fun i hi _ => by simp
      rw [hof]
      exact ⟨hlen, heval⟩
    · refine List.ext_getElem (by simp [hwlen]) fun i hi _ => by simp

private theorem length_encCP_apply (x : CircuitPrefix) :
    (encCP x).length =
      2 * (Boolean.encCircuit 1 x.1).length + 1 + (2 * x.2.1 + 1 + x.2.2.length) := by
  simp [encCP, length_frame, encUnary_apply, encBits_apply]

/-- One-bit self-reduction of circuit satisfiability (`prefixWitnessSet`). -/
private def circuitPrefixSelfReducible : SelfReducible encCP prefixWitnessSet where
  len x := x.2.1
  child x b := (x.1, (x.2.1 - 1, x.2.2 ++ [b]))
  length_eq _ _ hw := (mem_prefixWitnessSet.mp hw).1
  cons_mem_iff x hx b w := by
    simp only [mem_prefixWitnessSet, List.length_cons, List.length_append, List.length_nil,
      List.append_assoc, List.singleton_append]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
  len_child _ _ _ := rfl
  length_child_le x hx b := by
    simp only [length_encCP_apply, List.length_append, List.length_singleton]
    omega
  len_polytime :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.snd (Boolean.encCircuit 1) (encPair encUnary encBits))
  child_polytime := by
    have hx := ComputableInPolyTime.fst encCP encBool
    have hb := ComputableInPolyTime.snd encCP encBool
    have hc : ComputableInPolyTime (fun p : CircuitPrefix × Bool => p.1.1)
        (encPair encCP encBool) (Boolean.encCircuit 1) :=
      (ComputableInPolyTime.fst _ _).comp hx
    have hrem : ComputableInPolyTime (fun p : CircuitPrefix × Bool => p.1.2.1)
        (encPair encCP encBool) encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hx)
    have hpref : ComputableInPolyTime (fun p : CircuitPrefix × Bool => p.1.2.2)
        (encPair encCP encBool) encBits :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hx)
    have hremPred : ComputableInPolyTime (fun p : CircuitPrefix × Bool => p.1.2.1 - 1)
        (encPair encCP encBool) encUnary := by
      fun_prop
    have hbList : ComputableInPolyTime (fun p : CircuitPrefix × Bool => [p.2])
        (encPair encCP encBool) encBits :=
      (ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool)
        (encOut := encBits) (fun _ => rfl)).comp hb
    exact hc.prod (hremPred.prod (hpref.bitsAppend hbList))
  nil_mem_polytime := by
    have hc : ComputableInPolyTime (fun x : CircuitPrefix => x.1) encCP (Boolean.encCircuit 1) :=
      ComputableInPolyTime.fst _ _
    have hrem : ComputableInPolyTime (fun x : CircuitPrefix => x.2.1) encCP encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hpref : ComputableInPolyTime (fun x : CircuitPrefix => x.2.2) encCP encBits :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hn : ComputableInPolyTime (fun x : CircuitPrefix => x.1.1) encCP encUnary :=
      (Boolean.computableInPolyTime_arity_code 1).fst'.comp hc
    have heval : ComputableInPolyTime
        (fun x : CircuitPrefix => x.1.2.eval Boolean.interpretation
          (BitString.ofList x.1.1 x.2.2) 0) encCP encBool :=
      Boolean.computableInPolyTime_evalCircuit hc hpref
    have hcomb : ComputableInPolyTime
        (fun x : CircuitPrefix =>
          (x.2.1 == 0) && (x.2.2.length == x.1.1) &&
            x.1.2.eval Boolean.interpretation (BitString.ofList x.1.1 x.2.2) 0) encCP encBool := by
      fun_prop
    have heq : (fun x : CircuitPrefix => decide ([] ∈ prefixWitnessSet x)) =
        (fun x : CircuitPrefix =>
          (x.2.1 == 0) && (x.2.2.length == x.1.1) &&
            x.1.2.eval Boolean.interpretation (BitString.ofList x.1.1 x.2.2) 0) := by
      funext x
      by_cases h : [] ∈ prefixWitnessSet x
      · rw [decide_eq_true h]
        obtain ⟨h1, h2, h3⟩ := mem_prefixWitnessSet.mp h
        simp only [List.length_nil] at h1
        simp only [List.append_nil] at h3
        have hrem0 : x.2.1 = 0 := h1.symm
        have hplen : x.2.2.length = x.1.1 := by omega
        simp [hrem0, hplen, h3]
      · rw [decide_eq_false h]
        symm
        by_contra htrue
        simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at htrue
        obtain ⟨⟨hrem0, hplen⟩, hev⟩ := htrue
        exact h (mem_prefixWitnessSet.mpr ⟨by simp [hrem0], by omega, by simpa using hev⟩)
    rw [heq]
    exact hcomb

/-- Bijection between `prefixWitnessSet x` and `N`-bit zero-padded witness strings (`x.2.1 ≤ N`). -/
private theorem card_prefixWitness_eq (x : CircuitPrefix) (N : ℕ) (hrem_le : x.2.1 ≤ N) :
    (Finset.univ.filter fun w : BitString N =>
      ((x.2.2.length + x.2.1 == x.1.1) &&
        x.1.2.eval Boolean.interpretation
          (BitString.ofList x.1.1 (x.2.2 ++ (List.ofFn w).take x.2.1)) 0 &&
        ((List.ofFn w).drop x.2.1).all (fun b => b == false)) = true).card =
    (prefixWitnessSet x).card := by
  refine Finset.card_bij'
    (fun w _ => (List.ofFn w).take x.2.1)
    (fun v _ => BitString.ofList N (v ++ List.replicate (N - x.2.1) false))
    ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq] at hw
    rw [mem_prefixWitnessSet]
    exact ⟨by rw [List.length_take, List.length_ofFn, Nat.min_eq_left hrem_le], hw.1.1, hw.1.2⟩
  · intro v hv
    obtain ⟨hvlen, hsum, hev⟩ := mem_prefixWitnessSet.mp hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
    have hlen_app : (v ++ List.replicate (N - x.2.1) false).length = N := by
      rw [List.length_append, List.length_replicate, hvlen]; omega
    have hof : List.ofFn (BitString.ofList N (v ++ List.replicate (N - x.2.1) false)) =
        v ++ List.replicate (N - x.2.1) false := by
      rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length hlen_app.symm.le,
        List.take_of_length_le hlen_app.le]
    rw [hof, List.take_append_of_le_length hvlen.symm.le, List.take_of_length_le hvlen.le,
      List.drop_append_of_le_length hvlen.symm.le, List.drop_eq_nil_of_le hvlen.le,
      List.nil_append]
    refine ⟨⟨hsum, hev⟩, ?_⟩
    simp [List.all_replicate]
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true] at hw
    funext i
    simp only [BitString.ofList]
    have hlen_take : ((List.ofFn w).take x.2.1).length = x.2.1 := by
      rw [List.length_take, List.length_ofFn, Nat.min_eq_left hrem_le]
    by_cases hi : i.1 < x.2.1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        List.getElem?_take_of_lt hi, List.getElem?_ofFn, dite_eq_left i.2]
      rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      have hdrop_len : ((List.ofFn w).drop x.2.1).length = N - x.2.1 := by
        rw [List.length_drop, List.length_ofFn]
      have hi_lt : i.1 < N := i.2
      have hi2 : i.1 - x.2.1 < ((List.ofFn w).drop x.2.1).length := by
        rw [hdrop_len]; exact Nat.sub_lt_sub_right (Nat.le_of_not_lt hi) hi_lt
      have hget := List.getElem_mem hi2
      have hval_eq : ((List.ofFn w).drop x.2.1)[i.1 - x.2.1]'hi2 = w i := by
        rw [List.getElem_drop, List.getElem_ofFn]
        congr 1; exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hi))
      rw [hval_eq] at hget
      have hfalse : w i = false := hw.2 (w i) hget
      rw [hfalse, List.getElem?_replicate]
      have hlt_sub : i.1 - ((List.ofFn w).take x.2.1).length < N - x.2.1 := by
        rw [hlen_take]; exact Nat.sub_lt_sub_right (Nat.le_of_not_lt hi) hi_lt
      rw [ite_eq_left hlt_sub]
      rfl
  · intro v hv
    obtain ⟨hvlen, _, _⟩ := mem_prefixWitnessSet.mp hv
    have hlen_app : (v ++ List.replicate (N - x.2.1) false).length = N := by
      rw [List.length_append, List.length_replicate, hvlen]; omega
    rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length hlen_app.symm.le,
      List.take_of_length_le hlen_app.le,
      List.take_append_of_le_length hvlen.symm.le, List.take_of_length_le hvlen.le]

/-- Padded witness counting `(x, p) ↦ |(prefixWitnessSet x)|` belongs to `#P`. -/
private theorem prefixWitnessCount_mem_SharpP :
    (fun q : CircuitPrefix × ℕ => (prefixWitnessSet q.1).card) ∈
      SharpP (encPair encCP encUnary) := by
  let V : (CircuitPrefix × ℕ) × List Bool → Bool := fun ⟨⟨x, _⟩, w⟩ =>
    (x.2.2.length + x.2.1 == x.1.1) &&
      x.1.2.eval Boolean.interpretation (BitString.ofList x.1.1 (x.2.2 ++ w.take x.2.1)) 0 &&
      (w.drop x.2.1).all (fun b => b == false)
  refine ⟨Polynomial.X, V, ?_, fun ⟨x, p⟩ => ?_⟩
  · have hq := ComputableInPolyTime.fst (encPair encCP encUnary) encBits
    have hw := ComputableInPolyTime.snd (encPair encCP encUnary) encBits
    have hx := (ComputableInPolyTime.fst encCP encUnary).comp hq
    have hc := (ComputableInPolyTime.fst (Boolean.encCircuit 1) (encPair encUnary encBits)).comp hx
    have hrem := (ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.snd (Boolean.encCircuit 1) (encPair encUnary encBits)).comp hx)
    have hpref := (ComputableInPolyTime.snd encUnary encBits).comp
      ((ComputableInPolyTime.snd (Boolean.encCircuit 1) (encPair encUnary encBits)).comp hx)
    have hn := (Boolean.computableInPolyTime_arity_code 1).fst'.comp hc
    have hwtake := ComputableInPolyTime.bitsTakeWithInput hw hrem
    have hwdrop := ComputableInPolyTime.bitsDropWithInput hw hrem
    have heval := Boolean.computableInPolyTime_evalCircuit hc (hpref.bitsAppend hwtake)
    have hall := ComputableInPolyTime.bitsAllWithInput
      (test := fun (_ : (CircuitPrefix × ℕ) × List Bool) (b : Bool) => b == false) hwdrop
      (by fun_prop : ComputableInPolyTime
        (fun z : ((CircuitPrefix × ℕ) × List Bool) × Bool => z.2 == false)
        (encPair (encPair (encPair encCP encUnary) encBits) encBool) encBool)
    have hlenEq : ComputableInPolyTime
        (fun z : (CircuitPrefix × ℕ) × List Bool => z.1.1.2.2.length + z.1.1.2.1 == z.1.1.1.1)
        (encPair (encPair encCP encUnary) encBits) encBool := by
      fun_prop
    have hV : ComputableInPolyTime V (encPair (encPair encCP encUnary) encBits) encBool := by
      dsimp only [V]
      fun_prop
    exact hV
  · have hrem_le : x.2.1 ≤ (encPair encCP encUnary (x, p)).length := by
      rw [length_encPair]
      dsimp only
      rw [length_encCP_apply]
      omega
    rw [Polynomial.eval_X, acceptCount]
    exact (card_prefixWitness_eq x (encPair encCP encUnary (x, p)).length hrem_le).symm

/-! ### Fact `fact:approx-sampling-NP-oracle` (`Hardness.tex:61-67`) Under `NP ⊆ P` -/

/-- **Fact `fact:approx-sampling-NP-oracle`** (`Hardness.tex:61-67`, Jerrum–Valiant–Vazirani
specialized to `NP ⊆ P`): assuming `∀ {β} (encB), NP encB ⊆ P encB`, there exists a strict PPT
sampler `S` on De Morgan circuits `φ` such that for every accepting input `x` of `φ`,
`0.9 / |φ⁻¹(1)| ≤ Pr[S(φ) = some (ofFn x)] ≤ 1.1 / |φ⁻¹(1)|`. -/
theorem fact_approx_sampling_NP_oracle
    (hNP_P : ∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ P encB) :
    ∃ S : (Σ n, Circuit Boolean.signature n 1) → ProbComp (Option (List Bool)),
      IsPPTOn (Boolean.encCircuit 1) (encOption encBits) S ∧
      ∀ (c : Σ n, Circuit Boolean.signature n 1) (x : BitString c.1),
        c.2.eval Boolean.interpretation x 0 = true →
        let M : ℝ := ((Finset.univ.filter fun y : BitString c.1 =>
          c.2.eval Boolean.interpretation y 0 = true).card : ℝ)
        (9 / 10 : ℝ) / M ≤ (ProbComp.eval (S c) (some (List.ofFn x))).toReal ∧
        (ProbComp.eval (S c) (some (List.ofFn x))).toReal ≤ (11 / 10 : ℝ) / M := by
  obtain ⟨Adet, hAdet_pt, hAdet_acc⟩ :=
    SharpP.exists_deterministic_approxCount_of_NP_subset_P hNP_P
      prefixWitnessCount_mem_SharpP (Polynomial.X + 1) (by intro n; simp)
  -- Deterministic FPRAS for `prefixWitnessSet`.
  let Afpras : CircuitPrefix → ℕ → ℕ → ProbComp (ℕ × ℕ) :=
    fun x p _t => pure (Adet (x, p), 1)
  have hFPRAS : IsFPRAS encCP (fun x => (prefixWitnessSet x).card) Afpras := by
    refine ⟨?_, fun x p t hp => ?_⟩
    · have hpt : ComputableInPolyTime
          (fun z : CircuitPrefix × (ℕ × ℕ) => (Adet (z.1, z.2.1), (1 : ℕ)))
          (encPair encCP (encPair encUnary encUnary)) (encPair encNat encNat) := by
        have hx := ComputableInPolyTime.fst encCP (encPair encUnary encUnary)
        have hp' := (ComputableInPolyTime.fst encUnary encUnary).comp
          (ComputableInPolyTime.snd encCP (encPair encUnary encUnary))
        exact (hAdet_pt.comp (hx.prod hp')).prod (ComputableInPolyTime.const 1)
      exact hpt.isPPTOn
    · have ⟨hle, hup⟩ := hAdet_acc (x, p)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hup
      set L := (encPair encCP encUnary (x, p)).length
      have hp_le_L : p ≤ L := by
        dsimp only [L]
        rw [length_encPair, encUnary_apply, List.length_replicate]
        omega
      have happrox : ApproxWithin (prefixWitnessSet x).card p (Adet (x, p)) 1 := by
        refine ⟨by omega, ?_⟩
        rw [Nat.cast_one, div_one]
        have hdiff_nonneg : (0 : ℝ) ≤ (Adet (x, p) : ℝ) - ((prefixWitnessSet x).card : ℝ) :=
          sub_nonneg.mpr (by exact_mod_cast hle)
        rw [abs_of_nonneg hdiff_nonneg]
        have hup_r : ((L : ℝ) + 1) * (Adet (x, p) : ℝ) ≤
            ((L : ℝ) + 2) * ((prefixWitnessSet x).card : ℝ) := by exact_mod_cast hup
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
        have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
        have h1 : (Adet (x, p) : ℝ) - ((prefixWitnessSet x).card : ℝ) ≤
            ((prefixWitnessSet x).card : ℝ) / ((L : ℝ) + 1) := by
          rw [le_div_iff₀ hL1_pos]; linarith
        refine h1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp_pos ?_)
        have : (p : ℝ) ≤ (L : ℝ) := by exact_mod_cast hp_le_L
        linarith
      have heval_one : ((ProbComp.eval (Afpras x p t)).toOuterMeasure
          {out | ApproxWithin (prefixWitnessSet x).card p out.1 out.2}).toReal = 1 := by
        simp [Afpras, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply, happrox]
      rw [heval_one]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
      linarith
  let S : (Σ n, Circuit Boolean.signature n 1) → ProbComp (Option (List Bool)) :=
    fun c => circuitPrefixSelfReducible.sampler Afpras (c, (c.1, [])) (c.1 + 4)
  refine ⟨S, ?_, fun c x hx => ?_⟩
  · have hsamp := circuitPrefixSelfReducible.isPPTOn_sampler Afpras hFPRAS.1
    have hprep : ComputableInPolyTime
        (fun c : Σ n, Circuit Boolean.signature n 1 => ((c, (c.1, ([] : List Bool))), c.1 + 4))
        (Boolean.encCircuit 1) (encPair encCP encUnary) := by
      have hid : ComputableInPolyTime (fun c : Σ n, Circuit Boolean.signature n 1 => c)
          (Boolean.encCircuit 1) (Boolean.encCircuit 1) := ComputableInPolyTime.id'
      have hn : ComputableInPolyTime (fun c : Σ n, Circuit Boolean.signature n 1 => c.1)
          (Boolean.encCircuit 1) encUnary := (Boolean.computableInPolyTime_arity_code 1).fst'
      have hnil : ComputableInPolyTime
          (fun _ : Σ n, Circuit Boolean.signature n 1 => ([] : List Bool))
          (Boolean.encCircuit 1) encBits := ComputableInPolyTime.const []
      have hq : ComputableInPolyTime (fun c : Σ n, Circuit Boolean.signature n 1 => c.1 + 4)
          (Boolean.encCircuit 1) encUnary := by fun_prop
      exact (hid.prod (hn.prod hnil)).prod hq
    exact hsamp.preprocess hprep
  · -- Total variation distance `≤ 2^{-(c.1 + 4)} ≤ 0.1 / |satSet c|`.
    let x0 : CircuitPrefix := (c, (c.1, []))
    have hclose := circuitPrefixSelfReducible.closeTo_sampler_of_isFPRAS hFPRAS x0 (c.1 + 4)
    have hmem : List.ofFn x ∈ prefixWitnessSet x0 := by
      rw [mem_prefixWitnessSet]
      refine ⟨List.length_ofFn, by simp [x0], ?_⟩
      simp only [x0, List.nil_append]
      have hof : BitString.ofList c.1 (List.ofFn x) = x := by
        funext i; simp [BitString.ofList]
      rw [hof]
      exact hx
    have hcard_eq : (prefixWitnessSet x0).card =
        (Finset.univ.filter fun y : BitString c.1 =>
          c.2.eval Boolean.interpretation y 0 = true).card := by
      refine Finset.card_bij'
        (fun w _ => BitString.ofList c.1 w)
        (fun y _ => List.ofFn y)
        ?_ ?_ ?_ ?_
      · intro w hw
        obtain ⟨hwlen, _, hev⟩ := mem_prefixWitnessSet.mp hw
        simp only [x0, List.nil_append] at hev
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩
      · intro y hy
        rw [mem_prefixWitnessSet]
        have hev := (Finset.mem_filter.mp hy).2
        refine ⟨List.length_ofFn, by simp [x0], ?_⟩
        have hof : BitString.ofList c.1 ([] ++ List.ofFn y) = y := by
          funext i; simp [BitString.ofList]
        simpa [x0, hof] using hev
      · intro w hw
        obtain ⟨hwlen, _, _⟩ := mem_prefixWitnessSet.mp hw
        have hwlen' : w.length = c.1 := hwlen
        rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]
      · intro y _
        funext i; simp [BitString.ofList]
    have hM_le : ((prefixWitnessSet x0).card : ℝ) ≤ (2 : ℝ) ^ c.1 := by
      exact_mod_cast circuitPrefixSelfReducible.card_le_two_pow_len x0
    have hM_pos : (0 : ℝ) < ((prefixWitnessSet x0).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨List.ofFn x, hmem⟩
    have habs := CloseTo.abs_toReal_sub_le (by positivity) hclose {some (List.ofFn x)}
    rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
      uniformWitness_some_toReal, ite_eq_left hmem] at habs
    have hpow_le : (1 / 2 : ℝ) ^ (c.1 + 4) ≤ (1 / 10 : ℝ) / ((prefixWitnessSet x0).card : ℝ) := by
      rw [le_div_iff₀ hM_pos, pow_add]
      have h16 : (1 / 2 : ℝ) ^ 4 = 1 / 16 := by norm_num
      rw [h16]
      have hprod : (1 / 2 : ℝ) ^ c.1 * (2 : ℝ) ^ c.1 = 1 := by
        rw [← mul_pow]; norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) c.1]
    have hbd := habs.trans hpow_le
    rw [abs_le] at hbd
    dsimp only [S, x0]
    rw [← hcard_eq]
    have h9 : (9 / 10 : ℝ) / ((prefixWitnessSet x0).card : ℝ) =
        1 / ((prefixWitnessSet x0).card : ℝ) - (1 / 10 : ℝ) / ((prefixWitnessSet x0).card : ℝ) := by
      ring
    have h11 : (11 / 10 : ℝ) / ((prefixWitnessSet x0).card : ℝ) =
        1 / ((prefixWitnessSet x0).card : ℝ) + (1 / 10 : ℝ) / ((prefixWitnessSet x0).card : ℝ) := by
      ring
    rw [h9, h11]
    constructor <;> linarith

/-! ### Composable Wiring Helpers for Hardcoding Circuit Inputs -/

private theorem exists_wiring_id (ℓ : ℕ) :
    ∃ ρ : Fin ℓ → Fin ℓ ⊕ Bool, ∀ coins : BitString ℓ,
      List.ofFn (substitute ρ coins) = List.ofFn coins :=
  ⟨Sum.inl, fun _ => rfl⟩

private theorem exists_wiring_frame {ℓ M : ℕ} {f : BitString ℓ → List Bool}
    (hf : ∃ ρ : Fin M → Fin ℓ ⊕ Bool, ∀ coins, List.ofFn (substitute ρ coins) = f coins) :
    ∃ ρ' : Fin (2 * M + 1) → Fin ℓ ⊕ Bool, ∀ coins,
      List.ofFn (substitute ρ' coins) = frame (f coins) := by
  obtain ⟨ρ, hρ⟩ := hf
  refine ⟨fun j =>
    if h : j.1 < 2 * M then
      if j.1 % 2 = 0 then Sum.inr true else ρ ⟨j.1 / 2, by omega⟩
    else Sum.inr false, fun coins => ?_⟩
  have hlen : (f coins).length = M := by rw [← hρ coins, List.length_ofFn]
  refine List.ext_getElem (by simp [length_frame, hlen]) fun j hj1 hj2 => ?_
  rw [List.getElem_ofFn]
  have hframe_get : ∀ (w : List Bool) (k : ℕ) (hk : k < (frame w).length),
      (frame w)[k] =
        if h : k < 2 * w.length then
          if k % 2 = 0 then true else w[k / 2]'(by omega)
        else false := by
    intro w
    induction w with
    | nil =>
      intro k hk
      have hk0 : k = 0 := by simp [frame] at hk; omega
      subst hk0; simp [frame]
    | cons b w ih =>
      intro k hk
      cases k with
      | zero => simp [frame_cons]
      | succ k =>
        cases k with
        | zero =>
          have h1lt : 1 < 2 * (b :: w).length := by simp; omega
          simp only [frame_cons, List.getElem_cons_succ, List.getElem_cons_zero, h1lt, ↓reduceDIte]
          rfl
        | succ k =>
          simp only [frame_cons, List.getElem_cons_succ]
          rw [ih k (by simp [length_frame] at hk ⊢; omega)]
          have h1 : k + 1 + 1 < 2 * (b :: w).length ↔ k < 2 * w.length := by simp; omega
          have h2 : (k + 1 + 1) % 2 = 0 ↔ k % 2 = 0 := by omega
          have h3 : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
          by_cases hlt : k < 2 * w.length
          · simp only [h1.mpr hlt, hlt, ↓reduceDIte, h2]
            split_ifs with hev
            · rfl
            · simp [h3]
          · simp only [h1.not.mpr hlt, hlt, ↓reduceDIte]
  rw [hframe_get (f coins) j hj2]
  simp only [substitute, hlen]
  by_cases hlt : j < 2 * M
  · simp only [hlt, ↓reduceDIte]
    split_ifs with hev
    · rfl
    · have hget := congrArg (fun l : List Bool => l[j / 2]?) (hρ coins)
      have hj2' : j / 2 < M := by omega
      simp only [List.getElem?_ofFn, hj2', ↓reduceDIte] at hget
      rw [List.getElem?_eq_getElem (by omega)] at hget
      exact (Option.some.inj hget)
  · simp [hlt]

private theorem exists_wiring_append_const {ℓ M : ℕ} {f : BitString ℓ → List Bool}
    (hf : ∃ ρ : Fin M → Fin ℓ ⊕ Bool, ∀ coins, List.ofFn (substitute ρ coins) = f coins)
    (c : List Bool) :
    ∃ ρ' : Fin (M + c.length) → Fin ℓ ⊕ Bool, ∀ coins,
      List.ofFn (substitute ρ' coins) = f coins ++ c := by
  obtain ⟨ρ, hρ⟩ := hf
  refine ⟨fun j =>
    if h : j.1 < M then ρ ⟨j.1, h⟩ else Sum.inr (c[j.1 - M]'(by omega)), fun coins => ?_⟩
  have hlen : (f coins).length = M := by rw [← hρ coins, List.length_ofFn]
  refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 => ?_
  rw [List.getElem_ofFn]
  by_cases hlt : j < M
  · rw [List.getElem_append_left (by omega)]
    have hget := congrArg (fun l : List Bool => l[j]?) (hρ coins)
    simp only [List.getElem?_ofFn, hlt, ↓reduceDIte] at hget
    rw [List.getElem?_eq_getElem (by omega)] at hget
    simpa [substitute, hlt] using Option.some.inj hget
  · rw [List.getElem_append_right (by omega)]
    simp [substitute, hlt, hlen]

/-! ### Claim `claim:hard-to-prove` (`Hardness.tex:56-91`) -/

/-- **Claim `claim:hard-to-prove`** (`Hardness.tex:56-91`): `ExplicitEvasiveConjecture` implies
`P ≠ NP` (specifically, `¬ ∀ {β} (encB), NP encB ⊆ P encB`). -/
theorem claim_hard_to_prove (hConj : ExplicitEvasiveConjecture) :
    ¬ (∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ P encB) := by
  intro hNP_P
  obtain ⟨H, c_ev, hExpl, hSuper, hEvade⟩ := hConj
  obtain ⟨p_H, hp_H⟩ := hExpl
  obtain ⟨S, hS_ppt, hS_acc⟩ := fact_approx_sampling_NP_oracle hNP_P
  obtain ⟨c_coin, d_coin, evalCoin, hevalCoin, hlaw⟩ := hS_ppt.exists_polyTime_coin_evaluator
  -- Extract a `P/poly` language for `(coins, word, j) ↦ (evalCoin coins word).getD (j + 1) false`.
  let bitFn : (List Bool × List Bool) × ℕ → Bool :=
    fun p => (evalCoin p.1.1 p.1.2).getD (p.2 + 1) false
  have hbitFn : ComputableInPolyTime bitFn
      (encPair (encPair encBits encBits) encUnary) encBool := by
    have hp1 := ComputableInPolyTime.fst (encPair encBits encBits) encUnary
    have hj := ComputableInPolyTime.snd (encPair encBits encBits) encUnary
    have hj1 : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × ℕ => p.2 + 1)
        (encPair (encPair encBits encBits) encUnary) encUnary := by fun_prop
    exact ComputableInPolyTime.bitsGetDWithInput (hevalCoin.comp hp1) hj1 false
  obtain ⟨L_lang, hL_ppoly, hL_iff⟩ := PPoly.exists_of_polyTime hbitFn
  rw [mem_PPoly, Cslib.polynomiallyBounded_iff_le] at hL_ppoly
  obtain ⟨C_L, d_L, hC_L⟩ := hL_ppoly
  -- Build a polynomial bound `p_gen` on the generator circuit size for `H n`.
  obtain ⟨C_H, d_H, hC_H⟩ : ∃ C d, ∀ n, p_H.eval n ≤ C * (n + 1) ^ d := by
    refine ⟨∑ k ∈ Finset.range (p_H.natDegree + 1), p_H.coeff k, p_H.natDegree, fun n => ?_⟩
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_le : k ≤ p_H.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc p_H.coeff k * n ^ k
        ≤ p_H.coeff k * (n + 1) ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) k)
      _ ≤ p_H.coeff k * (n + 1) ^ p_H.natDegree :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) hk_le)
  -- For any `n`, bound `(encCircuit 1 ⟨n, φ⟩).length` by a polynomial in `n`.
  let W_bound (n : ℕ) : ℕ :=
    2 * n + 1 + (2 * (C_H * (n + 1) ^ d_H) * (23 + 8 * (n + C_H * (n + 1) ^ d_H)) + 1 +
      (2 * (n + C_H * (n + 1) ^ d_H) + 1))
  let L_bound (n : ℕ) : ℕ := c_coin * (W_bound n + 1) ^ d_coin
  let N_bound (n : ℕ) : ℕ := 2 * (2 * L_bound n + 1 + W_bound n) + 1 + n
  let S_bound (n : ℕ) : ℕ := max (max n 3) (n * (C_L * (N_bound n + 1) ^ d_L + 2))
  -- Show `S_bound n` is bounded by a `Polynomial ℕ`.
  have hS_poly : ∃ p_s : Polynomial ℕ, ∀ n, S_bound n ≤ p_s.eval n := by
    have hpb_W : PolynomiallyBounded W_bound := by
      dsimp only [W_bound]
      fun_prop
    have hpb_L : PolynomiallyBounded L_bound := by
      dsimp only [L_bound]
      fun_prop
    have hpb_N : PolynomiallyBounded N_bound := by
      dsimp only [N_bound]
      fun_prop
    have hpb_prod : PolynomiallyBounded (fun n => n * (C_L * (N_bound n + 1) ^ d_L + 2)) := by
      fun_prop
    have hpb_S : PolynomiallyBounded S_bound := by
      dsimp only [S_bound]
      refine ((PolynomiallyBounded.id.add (PolynomiallyBounded.const 3)).add
        hpb_prod).mono_of_le fun n => by
          change max (max n 3) (n * (C_L * (N_bound n + 1) ^ d_L + 2)) ≤
            n + 3 + n * (C_L * (N_bound n + 1) ^ d_L + 2)
          exact max_le (max_le (by omega) (by omega)) (Nat.le_add_left _ _)
    obtain ⟨C_s, d_s, hCs⟩ := Cslib.polynomiallyBounded_iff_le.mp hpb_S
    refine ⟨Polynomial.C C_s * (Polynomial.X + 1) ^ d_s, fun n => ?_⟩
    simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add] using hCs n
  obtain ⟨p_s, hp_s⟩ := hS_poly
  -- Choose `n` large enough that evasiveness holds for `s ≤ p_s.eval n` and `|H n| > 2 * (p_s.eval
  -- n)^c_ev`.
  obtain ⟨N₁, hN₁⟩ := hEvade p_s
  let q_big : Polynomial ℝ :=
    Polynomial.C 2 * ((p_s.map (Nat.castRingHom ℝ)) ^ c_ev) + Polynomial.C 2
  obtain ⟨N₂, hN₂⟩ := hSuper q_big
  let n := max N₁ N₂
  have hn₁ : N₁ ≤ n := le_max_left _ _
  have hn₂ : N₂ ≤ n := le_max_right _ _
  -- Explicit circuit `φ` deciding `H n`.
  obtain ⟨φ, hφ_size, hφ_eval⟩ := hp_H n
  let word : List Bool := Boolean.encCircuit 1 ⟨n, φ⟩
  have hword_le : word.length ≤ W_bound n := by
    dsimp only [word, W_bound]
    rw [Boolean.encCircuit_apply, length_encPair]
    dsimp only
    rw [encUnary_apply, List.length_replicate]
    have hcode := Boolean.length_encCode_le φ
    have hsz : φ.size ≤ C_H * (n + 1) ^ d_H := hφ_size.trans (hC_H n)
    have h1 : 2 * φ.size * (23 + 8 * (n + φ.size)) ≤
        2 * (C_H * (n + 1) ^ d_H) * (23 + 8 * (n + C_H * (n + 1) ^ d_H)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hsz) (by omega)
    omega
  let ℓ : ℕ := c_coin * (word.length + 1) ^ d_coin
  have hℓ_le : ℓ ≤ L_bound n :=
    Nat.mul_le_mul_left c_coin (Nat.pow_le_pow_left (Nat.add_le_add_right hword_le 1) d_coin)
  -- Construct the multi-output generator circuit `G : Circuit Boolean.signature ℓ n`.
  let genFn : BitString ℓ → BitString n :=
    fun coins j => bitFn ((List.ofFn coins, word), j.1)
  have hcomp_j : ∀ j : Fin n,
      complexity Boolean.interpretation (single fun coins : BitString ℓ => genFn coins j) ≤
        C_L * (N_bound n + 1) ^ d_L + 2 := by
    intro j
    let Nj : ℕ := 2 * (2 * ℓ + 1 + word.length) + 1 + (encUnary j.1).length
    have hNj_le : Nj ≤ N_bound n := by
      dsimp only [Nj, N_bound]
      rw [encUnary_apply, List.length_replicate]
      have hjlt : j.1 < n := j.2
      omega
    have hwir :=
      exists_wiring_append_const
        (exists_wiring_frame
          (exists_wiring_append_const
            (exists_wiring_frame (exists_wiring_id ℓ)) word))
        (encUnary j.1)
    obtain ⟨ρ, hρ⟩ := hwir
    have hfeq : (fun coins : BitString ℓ => genFn coins j) =
        fun coins => L_lang.slice Nj (substitute ρ coins) := by
      funext coins
      apply Bool.eq_iff_iff.mpr
      have henc : encPair (encPair encBits encBits) encUnary ((List.ofFn coins, word), j.1) =
          frame (frame (List.ofFn coins) ++ word) ++ encUnary j.1 := rfl
      rw [Language.slice_eq_true_iff, hρ coins, ← henc, ← hL_iff]
    rw [hfeq]
    calc complexity Boolean.interpretation
          (single fun coins => L_lang.slice Nj (substitute ρ coins))
        ≤ complexity Boolean.interpretation (single (L_lang.slice Nj)) + 2 :=
          complexity_substitute_le ρ (L_lang.slice Nj)
      _ ≤ C_L * (Nj + 1) ^ d_L + 2 := Nat.add_le_add_right (hC_L Nj) 2
      _ ≤ C_L * (N_bound n + 1) ^ d_L + 2 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left C_L
            (Nat.pow_le_pow_left (Nat.add_le_add_right hNj_le 1) d_L)) 2
  have hcomp_gen : complexity Boolean.interpretation genFn ≤ S_bound n := by
    refine (complexity_pi_le (I := Boolean.interpretation) (fun j coins => genFn coins j)).trans ?_
    calc ∑ j : Fin n, complexity Boolean.interpretation (single fun coins => genFn coins j)
        ≤ ∑ _j : Fin n, (C_L * (N_bound n + 1) ^ d_L + 2) :=
          Finset.sum_le_sum fun j _ => hcomp_j j
      _ = n * (C_L * (N_bound n + 1) ^ d_L + 2) := by simp
      _ ≤ S_bound n := le_max_right _ _
  obtain ⟨G, hG_comp, hG_size⟩ :=
    exists_computes_size_eq_complexity (I := Boolean.interpretation) (f := genFn)
  let s : ℕ := S_bound n
  have hs_ge3 : 3 ≤ s := (le_max_right n 3).trans (le_max_left _ _)
  have hs_ge_n : n ≤ s := (le_max_left n 3).trans (le_max_left _ _)
  have hs_le_p : s ≤ p_s.eval n := hp_s n
  have hD_size : IsSizeSDistribution n s (circuitDistribution G) :=
    ⟨ℓ, G, hG_size.le.trans hcomp_gen, rfl⟩
  -- Lower bound `(circuitDistribution G x).toReal ≥ 0.9 / |H n|` for all `x ∈ H n`.
  have hH_card_eq : (Finset.univ.filter fun y : BitString n =>
      φ.eval Boolean.interpretation y 0 = true).card = (H n).card := by
    congr 1; ext y; simp [hφ_eval y]
  have hH_pos : (0 : ℝ) < ((H n).card : ℝ) := by
    have hgt := hN₂ n hn₂
    have hq_nonneg : (0 : ℝ) ≤ q_big.eval (n : ℝ) := by
      dsimp only [q_big]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
      have hmap : (p_s.map (Nat.castRingHom ℝ)).eval (n : ℝ) = ((p_s.eval n : ℕ) : ℝ) := by
        simp
      rw [hmap]
      positivity
    linarith
  have hpt : ∀ x ∈ H n, (9 / 10 : ℝ) / ((H n).card : ℝ) ≤ (circuitDistribution G x).toReal := by
    intro x hx
    have hφx : φ.eval Boolean.interpretation x 0 = true := by
      rw [hφ_eval x]; exact decide_eq_true hx
    have hS_lo := (hS_acc ⟨n, φ⟩ x hφx).1
    dsimp only at hS_lo
    rw [hH_card_eq] at hS_lo
    -- Show `ProbComp.eval (S ⟨n, φ⟩) (some (List.ofFn x)) ≤ circuitDistribution G x`.
    have hle_enn : ProbComp.eval (S ⟨n, φ⟩) (some (List.ofFn x)) ≤ circuitDistribution G x := by
      have hinj := (encOption encBits).injective
      have hmap_eq : ProbComp.eval (S ⟨n, φ⟩) (some (List.ofFn x)) =
          ((ProbComp.eval (S ⟨n, φ⟩)).map (encOption encBits))
            (encOption encBits (some (List.ofFn x))) :=
        (PMF.map_apply_of_injective _ hinj _).symm
      rw [hmap_eq, hlaw ⟨n, φ⟩, circuitDistribution_eq_map]
      change (((PMF.uniformOfFintype (BitString ℓ)).map List.ofFn).map
            (fun coins => evalCoin coins word))
          (encOption encBits (some (List.ofFn x))) ≤
        ((PMF.uniformOfFintype (BitString ℓ)).map (G.eval Boolean.interpretation)) x
      rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
      refine tsum_le_tsum fun coins => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        apply h2
        rw [hG_comp coins]
        funext j
        dsimp only [genFn, bitFn]
        dsimp only [Function.comp_apply] at h1
        rw [← h1]
        simp [encOption_some]
      · exact zero_le
      · exact le_rfl
    exact hS_lo.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_enn)
  -- Therefore `circuitDistribution G` `(1 / s, s ^ c_ev)`-hits `H n`, contradicting `hEvade`.
  have hev := hN₁ n hn₁ s (max_le (by omega) hs_ge_n) hs_le_p (circuitDistribution G) hD_size
  have hhit : EpsKHit (circuitDistribution G) (H n) (1 / (s : ℝ)) (s ^ c_ev) := by
    intro Hstar hHstar
    have hbig : 2 * (((p_s.eval n : ℕ) : ℝ) ^ c_ev) + 2 < ((H n).card : ℝ) := by
      have hgt := hN₂ n hn₂
      dsimp only [q_big] at hgt
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at hgt
      have hmap : (p_s.map (Nat.castRingHom ℝ)).eval (n : ℝ) = ((p_s.eval n : ℕ) : ℝ) := by
        simp
      rw [hmap] at hgt
      exact hgt
    have hs_le_pr : (s : ℝ) ≤ ((p_s.eval n : ℕ) : ℝ) := by exact_mod_cast hs_le_p
    have hHstar_le : (Hstar.card : ℝ) ≤ ((H n).card : ℝ) / 2 := by
      have h1 : (Hstar.card : ℝ) ≤ (s : ℝ) ^ c_ev := by exact_mod_cast hHstar
      have h2 : (s : ℝ) ^ c_ev ≤ ((p_s.eval n : ℕ) : ℝ) ^ c_ev :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le_pr c_ev
      linarith
    have hdiff_card : ((H n).card : ℝ) / 2 ≤ (((H n) \ Hstar).card : ℝ) := by
      have hsub : (H n).card ≤ ((H n) \ Hstar).card + Hstar.card := by
        have := Finset.card_sdiff_add_card_inter (H n) Hstar
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := H n) (s₂ := Hstar))
        omega
      have hsub_r : ((H n).card : ℝ) ≤ (((H n) \ Hstar).card : ℝ) + (Hstar.card : ℝ) := by
        exact_mod_cast hsub
      linarith
    have hprob_ge : (9 / 20 : ℝ) ≤ probOfSet (circuitDistribution G) ((H n) \ Hstar) := by
      rw [probOfSet_eq_sum]
      calc (9 / 20 : ℝ)
          = (((H n).card : ℝ) / 2) * ((9 / 10 : ℝ) / ((H n).card : ℝ)) := by
            field_simp [hH_pos.ne']; ring
        _ ≤ (((H n) \ Hstar).card : ℝ) * ((9 / 10 : ℝ) / ((H n).card : ℝ)) :=
            mul_le_mul_of_nonneg_right hdiff_card (by positivity)
        _ = ∑ _x ∈ (H n) \ Hstar, (9 / 10 : ℝ) / ((H n).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ (H n) \ Hstar, (circuitDistribution G x).toReal :=
            Finset.sum_le_sum fun x hx => hpt x (Finset.mem_sdiff.mp hx).1
    have hinv_le : (1 : ℝ) / (s : ℝ) ≤ 9 / 20 := by
      have hs_r : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge3
      rw [div_le_iff₀ (by linarith)]
      linarith
    exact hinv_le.trans hprob_ge
  exact epsKHit_iff_not_epsKMiss.mp hhit hev

end Papers.arxiv_2512_01276
