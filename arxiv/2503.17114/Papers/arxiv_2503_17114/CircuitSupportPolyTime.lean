module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
public import Papers.arxiv_2503_17114.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Circuit Support Analysis and Small-Input Avoidance Primitives

This module provides reusable deterministic polynomial-time (`FP`) circuit analysis primitives
used across the paper's `FP` range-avoidance algorithms:

* `Papers.arxiv_2503_17114.dedupNat`: order-preserving deduplication of natural-number lists.
* `Papers.arxiv_2503_17114.wireSupportsCode`, `outputSupportsCode`: polynomial-time extraction
  of exact input-variable support lists for every wire and output of a multi-output circuit.
* `Papers.arxiv_2503_17114.bruteForceAvoid`: polynomial-time exhaustive range avoidance below
  any fixed constant input threshold `N₀`.
* `Papers.arxiv_2503_17114.tuplesOfLength`, `boolListOfAssign`, `listsMeet`: constant-arity
  tuple enumeration, sparse bitstring construction, and support intersection testing in `FP`.
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib Cslib.Circuits Finset
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Deduplication and Wire-Support Computation in Polynomial Time -/

/-- Order-preserving deduplication of a list of natural numbers. -/
@[expose]
def dedupNat (l : List ℕ) : List ℕ :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- `dedupNat` preserves any duplicate-free list. -/
theorem dedupNat_of_nodup {l : List ℕ} (h : l.Nodup) : dedupNat l = l := by
  have haux : ∀ (acc xs : List ℕ), (acc ++ xs).Nodup →
      xs.foldl (fun a x => if a.contains x then a else a ++ [x]) acc = acc ++ xs := by
    intro acc xs
    induction xs generalizing acc with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd
      have hnot : x ∉ acc := fun hx => by
        rw [List.nodup_append] at hnd
        exact hnd.2.2 x hx x (List.mem_cons_self ..) rfl
      have hc : acc.contains x = false := by simp [hnot]
      simp only [List.foldl_cons, hc, Bool.false_eq_true, ↓reduceIte]
      have hnd' : ((acc ++ [x]) ++ xs).Nodup := by simpa [List.append_assoc] using hnd
      simpa [List.append_assoc] using ih (acc ++ [x]) hnd'
  simpa [dedupNat] using haux [] l h

private theorem dedupNat_foldl_spec (l acc : List ℕ) (hnd : acc.Nodup) :
    let res := l.foldl (fun a x => if a.contains x then a else a ++ [x]) acc
    res.Nodup ∧ ∀ x, x ∈ res ↔ x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => exact ⟨hnd, fun x => by simp⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    split_ifs with hc
    · obtain ⟨h1, h2⟩ := ih acc hnd
      refine ⟨h1, fun x => ?_⟩
      rw [h2, List.mem_cons]
      have ha : a ∈ acc := List.contains_iff_mem.mp hc
      exact ⟨fun h => h.imp_right Or.inr, fun h => by
        rcases h with h | rfl | h
        · exact Or.inl h
        · exact Or.inl ha
        · exact Or.inr h⟩
    · have hna : a ∉ acc := fun h => hc (List.contains_iff_mem.mpr h)
      have hnd' : (acc ++ [a]).Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton a, by
        intro x hx y hy hxy; simp only [List.mem_singleton] at hy; subst hy; subst hxy
        exact hna hx⟩
      obtain ⟨h1, h2⟩ := ih (acc ++ [a]) hnd'
      refine ⟨h1, fun x => ?_⟩
      rw [h2]
      simp only [List.mem_append, List.mem_cons]
      tauto

/-- `dedupNat l` has no duplicates. -/
theorem nodup_dedupNat (l : List ℕ) : (dedupNat l).Nodup :=
  (dedupNat_foldl_spec l [] List.nodup_nil).1

/-- Membership in `dedupNat l` coincides with membership in `l`. -/
@[simp]
theorem mem_dedupNat {l : List ℕ} {x : ℕ} : x ∈ dedupNat l ↔ x ∈ l := by
  simpa [dedupNat] using (dedupNat_foldl_spec l [] List.nodup_nil).2 x

/-- Polynomial-time computability of `dedupNat`. -/
theorem computableInPolyTime_dedupNat :
    ComputableInPolyTime dedupNat (encList encNat) (encList encNat) := by
  have hstep : ComputableInPolyTime
      (fun p : List ℕ × ℕ => if p.1.contains p.2 then p.1 else p.1 ++ [p.2])
      (encPair (encList encNat) encNat) (encList encNat) := by
    have hcont : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.contains p.2)
        (encPair (encList encNat) encNat) encBool :=
      contains (fst _ _) (snd _ _)
    have hsnoc : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1 ++ [p.2])
        (encPair (encList encNat) encNat) (encList encNat) :=
      (listAppend encNat).comp ((fst _ _).prod (cons' (snd _ _) (const [])))
    exact hcont.ite (fst _ _) hsnoc
  refine foldl' (encA := encNat) (encB := encList encNat) (encL := encList encNat)
    (list := id) (init := fun _ => [])
    (step := fun acc x => if acc.contains x then acc else acc ++ [x])
    id' (const []) hstep
    (B := fun l => (encList encNat l).length) .self fun l i _ => ?_
  have hsub : ∀ (xs acc : List ℕ),
      (encList encNat (xs.foldl (fun a x => if a.contains x then a else a ++ [x]) acc)).length ≤
        (encList encNat acc).length + (encList encNat xs).length := by
    intro xs
    induction xs with
    | nil => intro acc; simp [encList_nil]
    | cons a as ih =>
      intro acc
      simp only [List.foldl_cons]
      split_ifs
      · exact (ih acc).trans (by rw [encList_cons, List.length_append]; omega)
      · refine (ih (acc ++ [a])).trans ?_
        have h1 : (encList encNat (acc ++ [a])).length =
            (encList encNat acc).length + (frame (encNat a)).length := by
          simp [encList_append, encList_cons, encList_nil]
        rw [h1, encList_cons, List.length_append]
        omega
  have h1 := hsub (l.take i) []
  simp only [encList_nil, List.length_nil, Nat.zero_add] at h1
  exact h1.trans (length_encList_take_le encNat l i)

/-- One step of propagating input-wire supports across a gate code. -/
@[expose]
def wireSupportStep {σ : Signature} (acc : List (List ℕ)) (g : σ.Op × List ℕ) :
    List (List ℕ) :=
  acc ++ [dedupNat (g.2.flatMap fun w => acc.getD w [])]

/-- Input-wire support lists for all wires `0, …, n + gates.length - 1` computed from raw gate
codes. -/
@[expose]
def wireSupportsCode {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ)) : List (List ℕ) :=
  gates.foldl wireSupportStep ((List.range n).map fun i => [i])

/-- Input-wire support lists for every output wire listed in `code.2`. -/
@[expose]
def outputSupportsCode {σ : Signature} (n : ℕ) (code : List (σ.Op × List ℕ) × List ℕ) :
    List (List ℕ) :=
  let supps := wireSupportsCode n code.1
  code.2.map fun o => supps.getD o []

private theorem wireSupportsCode_inv {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ)) :
    (wireSupportsCode n gates).length = n + gates.length ∧
      ∀ s ∈ wireSupportsCode n gates, s.Nodup ∧ ∀ v ∈ s, v < n := by
  have hfold : ∀ (gs : List (σ.Op × List ℕ)) (acc : List (List ℕ)),
      (∀ s ∈ acc, s.Nodup ∧ ∀ v ∈ s, v < n) →
      (gs.foldl wireSupportStep acc).length = acc.length + gs.length ∧
        ∀ s ∈ gs.foldl wireSupportStep acc, s.Nodup ∧ ∀ v ∈ s, v < n := by
    intro gs
    induction gs with
    | nil => intro acc h; exact ⟨by simp, h⟩
    | cons g gs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      have hnew : (dedupNat (g.2.flatMap fun w => acc.getD w [])).Nodup ∧
          ∀ v ∈ dedupNat (g.2.flatMap fun w => acc.getD w []), v < n := by
        refine ⟨nodup_dedupNat _, fun v hv => ?_⟩
        rw [mem_dedupNat, List.mem_flatMap] at hv
        obtain ⟨w, -, hvw⟩ := hv
        by_cases hw : w < acc.length
        · rw [List.getD_eq_getElem _ _ hw] at hvw
          exact (hacc _ (List.getElem_mem hw)).2 v hvw
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hw)] at hvw
          cases hvw
      have hacc' : ∀ s ∈ wireSupportStep acc g, s.Nodup ∧ ∀ v ∈ s, v < n := by
        intro s hs
        simp only [wireSupportStep, List.mem_append, List.mem_singleton] at hs
        rcases hs with hs | rfl
        · exact hacc s hs
        · exact hnew
      obtain ⟨hl, hi⟩ := ih (wireSupportStep acc g) hacc'
      refine ⟨?_, hi⟩
      rw [hl]
      simp only [wireSupportStep, List.length_append, List.length_cons, List.length_nil]
      omega
  have hinit : ∀ s ∈ ((List.range n).map fun i => [i]), s.Nodup ∧ ∀ v ∈ s, v < n := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    exact ⟨List.nodup_singleton i, fun v hv => by
      simp only [List.mem_singleton] at hv; subst hv; exact List.mem_range.mp hi⟩
  simpa [wireSupportsCode] using hfold gates ((List.range n).map fun i => [i]) hinit

private theorem wireSupportsCode_program {σ : Signature} {n g : ℕ} (p : Program σ n g) :
    (wireSupportsCode n p.code).length = n + g ∧
      ∀ w : Wire n g,
        ((wireSupportsCode n p.code).getD w.toNat []).Nodup ∧
          ∀ i : ℕ, i ∈ (wireSupportsCode n p.code).getD w.toNat [] ↔
            ∃ h : i < n, ⟨i, h⟩ ∈ p.wireSupport w := by
  induction p with
  | empty =>
    refine ⟨by simp [wireSupportsCode], fun w => ?_⟩
    cases w with
    | input a =>
      have ha : (Wire.input a : Wire n 0).toNat = a.val := rfl
      rw [ha]
      have hget : (wireSupportsCode n
          (Program.empty (σ := σ) (inputCount := n)).code).getD a.val [] = [a.val] := by
        have hlen : a.val < (wireSupportsCode n
            (Program.empty (σ := σ) (inputCount := n)).code).length := by
          simp [wireSupportsCode, a.isLt]
        rw [List.getD_eq_getElem _ _ hlen]
        simp [wireSupportsCode]
      rw [hget, Program.wireSupport_input]
      refine ⟨List.nodup_singleton _, fun i => ?_⟩
      simp only [List.mem_singleton, Finset.mem_singleton]
      exact ⟨fun h => ⟨h ▸ a.isLt, Fin.ext h⟩, fun ⟨_, h⟩ => congrArg Fin.val h⟩
    | gate k => exact Fin.elim0 k
  | @gate g q line ih =>
    obtain ⟨hlen, hspec⟩ := ih
    have hstep : wireSupportsCode n (q.gate line).code =
        wireSupportStep (wireSupportsCode n q.code) line.code := by
      simp [wireSupportsCode, Program.code_gate, List.foldl_append]
    have hlen' : (wireSupportsCode n (q.gate line).code).length = n + (g + 1) := by
      rw [hstep, wireSupportStep, List.length_append, List.length_singleton, hlen]; omega
    refine ⟨hlen', fun w => ?_⟩
    cases w with
    | input a =>
      have ha : (Wire.input a : Wire n (g + 1)).toNat = a.val := rfl
      have ha' : (Wire.input a : Wire n g).toNat = a.val := rfl
      rw [hstep, ha, wireSupportStep, List.getD_append _ _ _ _ (by omega)]
      simpa [ha'] using hspec (.input a)
    | gate j =>
      refine Fin.lastCases ?_ (fun k => ?_) j
      · have hlast : (Wire.gate (Fin.last g) : Wire n (g + 1)).toNat = n + g := rfl
        rw [hstep, hlast, wireSupportStep, List.getD_append_right _ _ _ _ (by omega)]
        rw [hlen, Nat.sub_self, List.getD_cons_zero, Program.wireSupport_gate_last]
        refine ⟨nodup_dedupNat _, fun i => ?_⟩
        rw [mem_dedupNat, List.mem_flatMap, Line.code]
        constructor
        · rintro ⟨wIdx, hwIdx, hi⟩
          simp only [List.mem_ofFn] at hwIdx
          obtain ⟨arg, rfl⟩ := hwIdx
          obtain ⟨h, hmem⟩ := ((hspec (line.wires arg)).2 i).mp hi
          exact ⟨h, Line.mem_inputSupport.mpr ⟨arg, hmem⟩⟩
        · rintro ⟨h, hmem⟩
          obtain ⟨arg, harg⟩ := Line.mem_inputSupport.mp hmem
          refine ⟨(line.wires arg).toNat, ?_, ((hspec (line.wires arg)).2 i).mpr ⟨h, harg⟩⟩
          exact List.mem_ofFn.mpr ⟨arg, rfl⟩
      · have hcs : (Wire.gate k.castSucc : Wire n (g + 1)).toNat = (Wire.gate k : Wire n g).toNat :=
          rfl
        have hlt : (Wire.gate k : Wire n g).toNat < (wireSupportsCode n q.code).length := by
          rw [hlen]; exact Wire.toNat_lt _
        rw [hstep, hcs, wireSupportStep, List.getD_append _ _ _ _ hlt]
        have hws : (q.gate line).wireSupport (.gate k.castSucc) = q.wireSupport (.gate k) :=
          Program.wireSupport_gate_castSucc q line (.gate k)
        rw [hws]
        exact hspec (.gate k)

/-- Exact specification of `outputSupportsCode` on any typed circuit `c`. -/
theorem outputSupportsCode_spec {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    (outputSupportsCode n c.code).length = m ∧
      (∀ j : Fin m, ((outputSupportsCode n c.code).getD j.val []).Nodup) ∧
      (∀ j : Fin m, ∀ i : ℕ,
        i ∈ (outputSupportsCode n c.code).getD j.val [] ↔
          ∃ h : i < n, ⟨i, h⟩ ∈ c.program.wireSupport (c.outputs j)) ∧
      (∀ j : Fin m,
        ((outputSupportsCode n c.code).getD j.val []).length =
          #(c.program.wireSupport (c.outputs j))) := by
  have hprog := (wireSupportsCode_program c.program).2
  have hlen : (outputSupportsCode n c.code).length = m := by
    simp [outputSupportsCode, Circuit.code]
  have hget : ∀ j : Fin m,
      (outputSupportsCode n c.code).getD j.val [] =
        (wireSupportsCode n c.program.code).getD (c.outputs j).toNat [] := by
    intro j
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact j.isLt)]
    simp [outputSupportsCode, Circuit.code]
  refine ⟨hlen, fun j => by rw [hget j]; exact (hprog (c.outputs j)).1,
    fun j i => by rw [hget j]; exact (hprog (c.outputs j)).2 i, fun j => ?_⟩
  have hnd : ((outputSupportsCode n c.code).getD j.val []).Nodup := by
    rw [hget j]; exact (hprog (c.outputs j)).1
  have hmem : ∀ i, i ∈ (outputSupportsCode n c.code).getD j.val [] ↔
      ∃ h : i < n, ⟨i, h⟩ ∈ c.program.wireSupport (c.outputs j) := fun i => by
    rw [hget j]; exact (hprog (c.outputs j)).2 i
  rw [← List.toFinset_card_of_nodup hnd]
  have heq : ((outputSupportsCode n c.code).getD j.val []).toFinset =
      (c.program.wireSupport (c.outputs j)).image Fin.val := by
    ext i
    simp only [List.mem_toFinset, Finset.mem_image, hmem]
    exact ⟨fun ⟨h, hm⟩ => ⟨⟨i, h⟩, hm, rfl⟩, fun ⟨a, ha, hval⟩ => ⟨hval ▸ a.isLt, by
      have : (⟨i, hval ▸ a.isLt⟩ : Fin n) = a := Fin.ext hval.symm
      rwa [this]⟩⟩
  rw [heq, Finset.card_image_of_injective _ Fin.val_injective]

/-- Polynomial-time computability of `outputSupportsCode` on encoded multi-output circuits. -/
theorem computableInPolyTime_outputSupportsCode {σ : Signature} (encOp : σ.Op ↪ List Bool) :
    ComputableInPolyTime
      (fun c : MultiCircuit σ => outputSupportsCode c.1 c.2.2.code)
      (encMultiCircuit encOp) (encList (encList encNat)) := by
  let encS := encList encNat
  let encSS := encList encS
  let encG := Circuit.encGate encOp
  have hstep : ComputableInPolyTime (fun p : List (List ℕ) × (σ.Op × List ℕ) =>
        wireSupportStep p.1 p.2)
      (encPair encSS encG) encSS := by
    have hflat : ComputableInPolyTime
        (fun p : List (List ℕ) × (σ.Op × List ℕ) => p.2.2.flatMap fun w => p.1.getD w [])
        (encPair encSS encG) encS := by
      refine flatMapWithInput ((snd _ _).comp (snd encSS encG)) ?_
      exact listGetD_binary [] ((fst encSS encG).comp (fst _ _)) (snd _ _)
    unfold wireSupportStep
    exact (listAppend encS).comp ((fst encSS encG).prod
      (cons' (computableInPolyTime_dedupNat.comp hflat) (const [])))
  have hview := computableInPolyTime_multiCircuit_view encOp
  have hn : ComputableInPolyTime (fun c : MultiCircuit σ => c.1)
      (encMultiCircuit encOp) encUnary := hview.fst'
  have hgates : ComputableInPolyTime (fun c : MultiCircuit σ => c.2.2.code.1)
      (encMultiCircuit encOp) (encList encG) := hview.snd'.snd'.fst'
  have houts : ComputableInPolyTime (fun c : MultiCircuit σ => c.2.2.code.2)
      (encMultiCircuit encOp) (encList encNat) := hview.snd'.snd'.snd'
  have hinit : ComputableInPolyTime (fun c : MultiCircuit σ => (List.range c.1).map fun i => [i])
      (encMultiCircuit encOp) encSS := by
    refine mapWithInput (range.comp hn) ?_
    exact cons' (unary_to_binary.comp (snd _ _)) (const [])
  have hwire : ComputableInPolyTime
      (fun c : MultiCircuit σ => wireSupportsCode c.1 c.2.2.code.1)
      (encMultiCircuit encOp) encSS := by
    unfold wireSupportsCode
    refine foldl' hgates hinit hstep
      (B := fun c => (c.1 + c.2.2.size) * (2 * (c.1 * (2 * c.1 + 1)) + 1)) ?_ fun c i _ => ?_
    · refine PolyBounded.of_forall_le 16 3 fun c => ?_
      have h1 : c.1 ≤ (encMultiCircuit encOp c).length := fst_le_length_encMultiCircuit encOp c
      have h2 : c.2.2.size ≤ (encMultiCircuit encOp c).length :=
        size_le_length_encMultiCircuit encOp c
      set L := (encMultiCircuit encOp c).length
      have h3 : (c.1 + c.2.2.size) * (2 * (c.1 * (2 * c.1 + 1)) + 1) ≤
          (2 * L) * (2 * (L * (2 * L + 1)) + 1) := by
        gcongr; omega
      have h4 : (2 * L) * (2 * (L * (2 * L + 1)) + 1) ≤ 16 * (L + 1) ^ 3 := by
        nlinarith [sq_nonneg L]
      exact h3.trans h4
    · have hinv := wireSupportsCode_inv c.1 (c.2.2.code.1.take i)
      have hlen_le : (wireSupportsCode c.1 (c.2.2.code.1.take i)).length ≤ c.1 + c.2.2.size := by
        rw [hinv.1, List.length_take, Circuit.length_code_fst]
        omega
      have hentry : ∀ s ∈ wireSupportsCode c.1 (c.2.2.code.1.take i),
          (encS s).length ≤ c.1 * (2 * c.1 + 1) := by
        intro s hs
        obtain ⟨hnd, hlt⟩ := hinv.2 s hs
        have hcard : s.length ≤ c.1 := by
          rw [← List.toFinset_card_of_nodup hnd]
          have hsub : s.toFinset ⊆ Finset.range c.1 := fun v hv =>
            Finset.mem_range.mpr (hlt v (List.mem_toFinset.mp hv))
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_range c.1)
        have hbits : ∀ v ∈ s, (encNat v).length ≤ c.1 := fun v hv =>
          (length_encNat_le_self v).trans (hlt v hv).le
        exact (length_encList_le encNat s hbits).trans (Nat.mul_le_mul_right _ hcard)
      exact (length_encList_le encS _ hentry).trans (Nat.mul_le_mul_right _ hlen_le)
  unfold outputSupportsCode
  refine mapWithInput houts ?_
  exact listGetD_binary [] (hwire.comp (fst _ _)) (snd _ _)

/-! ### 2. Constant-Threshold Brute-Force Range Avoidance & Fixed-Arity Tuple Search -/

/-- All bitstrings of exact length `k`. -/
@[expose]
def allBitStrings : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBitStrings k).map (false :: ·) ++ (allBitStrings k).map (true :: ·)

private theorem mem_allBitStrings {k : ℕ} {bs : List Bool} :
    bs ∈ allBitStrings k ↔ bs.length = k := by
  induction k generalizing bs with
  | zero => simp [allBitStrings]
  | succ k ih =>
    simp only [allBitStrings, List.mem_append, List.mem_map]
    cases bs with
    | nil => simp
    | cons b t =>
      cases b <;> simp [ih]

private theorem nodup_allBitStrings (k : ℕ) : (allBitStrings k).Nodup := by
  induction k with
  | zero => exact List.nodup_singleton []
  | succ k ih =>
    rw [allBitStrings, List.nodup_append]
    refine ⟨ih.map fun _ _ h => List.cons.inj h |>.2,
      ih.map fun _ _ h => List.cons.inj h |>.2, fun x hx y hy hxy => ?_⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hy
    cases hxy

private theorem length_allBitStrings (k : ℕ) : (allBitStrings k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [allBitStrings, ih, pow_succ]; omega

/-- All bitstrings of length at most `N`. -/
@[expose]
def allBitStringsUpTo : ℕ → List (List Bool)
  | 0 => allBitStrings 0
  | N + 1 => allBitStringsUpTo N ++ allBitStrings (N + 1)

private theorem mem_allBitStringsUpTo {N : ℕ} {bs : List Bool} :
    bs ∈ allBitStringsUpTo N ↔ bs.length ≤ N := by
  induction N with
  | zero => simp [allBitStringsUpTo, mem_allBitStrings]
  | succ N ih =>
    simp only [allBitStringsUpTo, List.mem_append, ih, mem_allBitStrings]
    omega

/-- Constant-threshold brute-force range-avoidance solver for circuits with `c.1 < N₀` and
`c.1 < c.2.1`: evaluates `c` on all `2^n` inputs and returns the first length-`(n + 1)` prefix
missing from `range(c)`, padded with `false` to length `m`. -/
@[expose]
def bruteForceAvoid {σ : Signature} (N₀ : ℕ) (I : Interpretation σ Bool) (c : MultiCircuit σ) :
    List Bool :=
  let inputs := (allBitStringsUpTo N₀).filter fun x => x.length == c.1
  let prefixes := inputs.map fun x => (evalOutputs I false c.2.2.code x).take (c.1 + 1)
  let cands := (allBitStringsUpTo (N₀ + 1)).filter fun y => y.length == c.1 + 1
  let chosen := (cands.find? fun y => !prefixes.contains y).elim
    (List.replicate (c.1 + 1) false) id
  chosen ++ List.replicate (c.2.1 - (c.1 + 1)) false

/-- Correctness of `bruteForceAvoid` whenever `c.1 < N₀` and `c.1 < c.2.1`. -/
theorem bruteForceAvoid_avoids {σ : Signature} {N₀ : ℕ} (I : Interpretation σ Bool)
    (c : MultiCircuit σ) (hN : c.1 < N₀) (hm : c.1 < c.2.1) :
    AvoidsRange c.2.2 I (bruteForceAvoid N₀ I c) := by
  classical
  dsimp only [bruteForceAvoid]
  set inputs := (allBitStringsUpTo N₀).filter fun x => x.length == c.1
  set prefixes := inputs.map fun x => (evalOutputs I false c.2.2.code x).take (c.1 + 1)
  set cands := (allBitStringsUpTo (N₀ + 1)).filter fun y => y.length == c.1 + 1
  have hsub_in : inputs.toFinset ⊆ (allBitStrings c.1).toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact mem_allBitStrings.mpr (beq_iff_eq.mp (List.mem_filter.mp hx).2)
  have hcard_pref : prefixes.toFinset.card ≤ 2 ^ c.1 := by
    have h1 : prefixes.toFinset = inputs.toFinset.image
        (fun x => (evalOutputs I false c.2.2.code x).take (c.1 + 1)) := by
      ext y; simp [prefixes]
    rw [h1]
    calc (inputs.toFinset.image _).card ≤ inputs.toFinset.card := Finset.card_image_le
      _ ≤ (allBitStrings c.1).toFinset.card := Finset.card_le_card hsub_in
      _ = 2 ^ c.1 := by
        rw [List.toFinset_card_of_nodup (nodup_allBitStrings _), length_allBitStrings]
  have hsub_cands : (allBitStrings (c.1 + 1)).toFinset ⊆ cands.toFinset := by
    intro y hy
    rw [List.mem_toFinset] at hy ⊢
    have hlen : y.length = c.1 + 1 := mem_allBitStrings.mp hy
    exact List.mem_filter.mpr ⟨mem_allBitStringsUpTo.mpr (by omega), beq_iff_eq.mpr hlen⟩
  have hcard_cands : 2 ^ (c.1 + 1) ≤ cands.toFinset.card := by
    calc 2 ^ (c.1 + 1) = (allBitStrings (c.1 + 1)).toFinset.card := by
          rw [List.toFinset_card_of_nodup (nodup_allBitStrings _), length_allBitStrings]
      _ ≤ cands.toFinset.card := Finset.card_le_card hsub_cands
  have hex : ∃ y ∈ cands, !prefixes.contains y = true := by
    by_contra hall
    push Not at hall
    have hsub : cands.toFinset ⊆ prefixes.toFinset := by
      intro y hy
      rw [List.mem_toFinset] at hy ⊢
      by_contra hn
      exact hall y hy (by simp [hn])
    have hle := (Finset.card_le_card hsub).trans hcard_pref
    have hpow : 2 ^ (c.1 + 1) = 2 * 2 ^ c.1 := by rw [pow_succ]; ring
    have hpos : 0 < 2 ^ c.1 := Nat.two_pow_pos _
    omega
  obtain ⟨p, hp_find⟩ : ∃ p, (cands.find? fun y => !prefixes.contains y) = some p := by
    cases h : cands.find? fun y => !prefixes.contains y with
    | none =>
      obtain ⟨y, hy, hpy⟩ := hex
      exact absurd hpy (by simpa using List.find?_eq_none.mp h y hy)
    | some p => exact ⟨p, rfl⟩
  have hp_mem : p ∈ cands := List.mem_of_find?_eq_some hp_find
  have hp_not : (!prefixes.contains p) = true :=
    List.find?_some (p := fun y => !prefixes.contains y) hp_find
  have hp_len : p.length = c.1 + 1 := beq_iff_eq.mp (List.mem_filter.mp hp_mem).2
  rw [hp_find]
  dsimp only [Option.elim, id_eq]
  refine ⟨by rw [List.length_append, hp_len, List.length_replicate]; omega, fun x hx => ?_⟩
  have hx_in : List.ofFn x ∈ inputs := List.mem_filter.mpr
    ⟨mem_allBitStringsUpTo.mpr (by rw [List.length_ofFn]; omega),
      beq_iff_eq.mpr (List.length_ofFn)⟩
  have htake : (evalOutputs I false c.2.2.code (List.ofFn x)).take (c.1 + 1) = p := by
    rw [Circuit.evalOutputs_code, hx, List.take_append_of_le_length hp_len.symm.le,
      List.take_of_length_le hp_len.le]
  have hp_in_pref : p ∈ prefixes := by
    rw [← htake]; exact List.mem_map_of_mem hx_in
  simp only [Bool.not_eq_true', Bool.eq_false_iff] at hp_not
  exact hp_not (List.contains_iff_mem.mpr hp_in_pref)

/-- Polynomial-time computability of `bruteForceAvoid` for any fixed constant threshold `N₀`. -/
theorem computableInPolyTime_bruteForceAvoid {σ : Signature}
    (encOp : σ.Op ↪ List Bool) [Finite σ.Op] (N₀ : ℕ) (I : Interpretation σ Bool) :
    ComputableInPolyTime (bruteForceAvoid N₀ I) (encMultiCircuit encOp) encBits := by
  have hview := computableInPolyTime_multiCircuit_view encOp
  have hn : ComputableInPolyTime (fun c : MultiCircuit σ => c.1)
      (encMultiCircuit encOp) encUnary := hview.fst'
  have hm : ComputableInPolyTime (fun c : MultiCircuit σ => c.2.1)
      (encMultiCircuit encOp) encUnary := hview.snd'.fst'
  have hcode : ComputableInPolyTime (fun c : MultiCircuit σ => c.2.2.code)
      (encMultiCircuit encOp) (Circuit.encCode encOp) := hview.snd'.snd'
  have hinputs : ComputableInPolyTime
      (fun c : MultiCircuit σ => (allBitStringsUpTo N₀).filter fun x => x.length == c.1)
      (encMultiCircuit encOp) (encList encBits) := by
    refine filterWithInput (const (allBitStringsUpTo N₀)) ?_
    exact ((length_list encBool).comp
      ((bits_encList_polyTime encBool).1.comp (snd _ _))).beq (hn.comp (fst _ _))
  have hpref : ComputableInPolyTime
      (fun c : MultiCircuit σ =>
        ((allBitStringsUpTo N₀).filter fun x => x.length == c.1).map fun x =>
          (evalOutputs I false c.2.2.code x).take (c.1 + 1))
      (encMultiCircuit encOp) (encList encBits) := by
    refine mapWithInput hinputs ?_
    have hev : ComputableInPolyTime
        (fun p : MultiCircuit σ × List Bool => evalOutputs I false p.1.2.2.code p.2)
        (encPair (encMultiCircuit encOp) encBits) encBits :=
      (bits_encList_polyTime encBool).2.comp
        (Circuits.computableInPolyTime_evalOutputs (eOp := encOp) (eU := encBool) I false
          (hcode.comp (fst _ _)) ((bits_encList_polyTime encBool).1.comp (snd _ _)))
    exact bitsTakeWithInput hev (unary_succ.comp (hn.comp (fst _ _)))
  have hcands : ComputableInPolyTime
      (fun c : MultiCircuit σ => (allBitStringsUpTo (N₀ + 1)).filter fun y => y.length == c.1 + 1)
      (encMultiCircuit encOp) (encList encBits) := by
    refine filterWithInput (const (allBitStringsUpTo (N₀ + 1))) ?_
    exact ((length_list encBool).comp
      ((bits_encList_polyTime encBool).1.comp (snd _ _))).beq
      (unary_succ.comp (hn.comp (fst _ _)))
  have hfind : ComputableInPolyTime
      (fun c : MultiCircuit σ =>
        ((allBitStringsUpTo (N₀ + 1)).filter fun y => y.length == c.1 + 1).find? fun y =>
          !(((allBitStringsUpTo N₀).filter fun x => x.length == c.1).map fun x =>
            (evalOutputs I false c.2.2.code x).take (c.1 + 1)).contains y)
      (encMultiCircuit encOp) (encOption encBits) := by
    refine findWithInput hcands ?_
    exact bool_not.comp (contains (hpref.comp (fst _ _)) (snd _ _))
  have hchosen : ComputableInPolyTime
      (fun c : MultiCircuit σ =>
        (((allBitStringsUpTo (N₀ + 1)).filter fun y => y.length == c.1 + 1).find? fun y =>
          !(((allBitStringsUpTo N₀).filter fun x => x.length == c.1).map fun x =>
            (evalOutputs I false c.2.2.code x).take (c.1 + 1)).contains y).elim
          (List.replicate (c.1 + 1) false) id)
      (encMultiCircuit encOp) encBits := by
    refine optionElimWithInput (body := fun _ y => y) hfind
      ((bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.replicate (unary_succ.comp hn) (const false)))
      (snd _ _)
  have hpad : ComputableInPolyTime
      (fun c : MultiCircuit σ => List.replicate (c.2.1 - (c.1 + 1)) false)
      (encMultiCircuit encOp) encBits :=
    (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate (unary_sub' hm (unary_succ.comp hn)) (const false))
  unfold bruteForceAvoid
  exact bitsAppend hchosen hpad

/-- All `r`-tuples of natural numbers in `{0, …, m - 1}`. -/
@[expose]
def tuplesOfLength : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | r + 1, m => (List.range m).flatMap fun i => (tuplesOfLength r m).map (i :: ·)

/-- Membership in `tuplesOfLength r m`. -/
theorem mem_tuplesOfLength {r m : ℕ} {t : List ℕ} :
    t ∈ tuplesOfLength r m ↔ t.length = r ∧ ∀ j ∈ t, j < m := by
  induction r generalizing t with
  | zero =>
    simp only [tuplesOfLength, List.mem_singleton]
    cases t <;> simp
  | succ r ih =>
    simp only [tuplesOfLength, List.mem_flatMap, List.mem_range, List.mem_map]
    cases t with
    | nil => simp
    | cons a l =>
      simp only [List.cons.injEq, List.length_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨i, hi, t', ht', rfl, rfl⟩
        obtain ⟨hl, hall⟩ := ih.mp ht'
        exact ⟨by omega, hi, hall⟩
      · rintro ⟨hl, ha, hall⟩
        exact ⟨a, ha, l, ih.mpr ⟨by omega, hall⟩, rfl, rfl⟩

/-- Polynomial-time computability of `tuplesOfLength r` for every fixed constant `r`. -/
theorem computableInPolyTime_tuplesOfLength (r : ℕ) :
    ComputableInPolyTime (tuplesOfLength r) encUnary (encList (encList encNat)) := by
  induction r with
  | zero => exact const [[]]
  | succ r ih =>
    change ComputableInPolyTime
      (fun m => (List.range m).flatMap fun i => (tuplesOfLength r m).map (i :: ·))
      encUnary (encList (encList encNat))
    refine flatMapWithInput range ?_
    refine mapWithInput (ih.comp (fst encUnary encUnary)) ?_
    exact cons' (unary_to_binary.comp ((snd encUnary encUnary).comp (fst _ _))) (snd _ _)

/-- Build a length-`m` bitstring from a list of `(index, bit)` overrides (defaulting to `false`,
taking the first matching entry if an index appears multiple times). -/
@[expose]
def boolListOfAssign (m : ℕ) (assign : List (ℕ × Bool)) : List Bool :=
  (List.range m).map fun j => (assign.find? fun p => p.1 == j).elim false Prod.snd

/-- Length of `boolListOfAssign m assign`. -/
@[simp]
theorem length_boolListOfAssign (m : ℕ) (assign : List (ℕ × Bool)) :
    (boolListOfAssign m assign).length = m := by
  simp [boolListOfAssign]

/-- Lookup at index `j < m` in `boolListOfAssign m assign`. -/
theorem getElem_boolListOfAssign {m j : ℕ} (hj : j < m) (assign : List (ℕ × Bool)) :
    (boolListOfAssign m assign)[j]'(by simp [hj]) =
      (assign.find? fun p => p.1 == j).elim false Prod.snd := by
  simp [boolListOfAssign]

/-- Polynomial-time computability of `boolListOfAssign`. -/
theorem computableInPolyTime_boolListOfAssign :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × Bool) => boolListOfAssign p.1 p.2)
      (encPair encUnary (encList (encPair encNat encBool))) encBits := by
  unfold boolListOfAssign
  refine (bits_encList_polyTime encBool).2.comp (mapWithInput (range.comp (fst _ _)) ?_)
  have hfind : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × Bool)) × ℕ => q.1.2.find? fun p => p.1 == q.2)
      (encPair (encPair encUnary (encList (encPair encNat encBool))) encUnary)
      (encOption (encPair encNat encBool)) := by
    refine findWithInput ((snd _ _).comp (fst _ _)) ?_
    exact ((fst encNat encBool).comp (snd _ _)).beq
      (unary_to_binary.comp ((snd _ _).comp (fst _ _)))
  exact optionElimWithInput (body := fun _ p => p.2) hfind (const false)
    ((snd encNat encBool).comp (snd _ _))

/-! ### 3. Disjointness / Intersection Check Helpers on Support Lists -/

/-- Decidable check that two support lists intersect. -/
@[expose]
def listsMeet (a b : List ℕ) : Bool :=
  a.any fun v => b.contains v

theorem listsMeet_eq_true_iff {a b : List ℕ} :
    listsMeet a b = true ↔ ∃ v, v ∈ a ∧ v ∈ b := by
  simp [listsMeet]

theorem computableInPolyTime_listsMeet :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => listsMeet p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool := by
  unfold listsMeet
  refine anyWithInput (fst _ _) ?_
  exact contains ((snd (encList encNat) (encList encNat)).comp (fst _ _)) (snd _ _)

end Papers.arxiv_2503_17114
