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

public import Papers.arxiv_2510_01953.GapCollapse
public import Papers.arxiv_2510_01953.AmplificationSelector
public import Papers.arxiv_2510_01953.PruningAndQueasy
public import CslibFrontier.Computability.Circuit.Quantum.Reversible
public import CslibFrontier.Computability.Circuit.Quantum.Reversible.Circuit
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5: Constant-Gap BQP Collapse for Constant `Qic^t`

This module formalizes Section 5 of arXiv:2510.01953:
* `mem_BQP_of_QicTimeBounded_le_const`: if `QicTimeBounded L t x ≤ c` for all sufficiently
  long strings `x` (where `t` is polynomially bounded and polynomial-time computable in unary), then
  `L ∈ BQP encBits`.
* `QicTimeBounded_gt_const_of_not_mem_BQP`: contrapositively, if `L ∉ BQP encBits`, then for
  every constant `c` and polynomial bound `t`, there exist infinitely many instances `x` with
  `QicTimeBounded L t x > c`.
* `mem_BQP_iff_exists_poly_const_QicTimeBounded`: exact characterization of `L ∈ BQP encBits`.

Also exports shared reversible block-copy and first-true selector circuit gadgets
(`copyBlocksCodes`, `parCopiesCodes`, `firstTrueSelectCodes`) reused in `Theorem4.lean`.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM GateCode Finset

/-! ### Section 1: Generic Polytime Circuit Helpers (`parCopiesCodes`, `copyBlocksCodes`, `swap`) -/

private theorem length_encList_ge_const {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    xs.length ≤ (encList enc xs).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, encList_cons, List.length_append, length_frame]
    omega

theorem le_length_of_decodeQuantumCircuit? {out : List Bool} {U : QuantumCircuitDesc}
    (hdec : decodeQuantumCircuit? out = some U) :
    U.1 ≤ out.length ∧ U.2.length ≤ out.length := by
  rw [eq_encQuantumCircuit_of_decodeQuantumCircuit? hdec]
  have hw : U.1 ≤ (encQuantumCircuit U).length := by
    simp only [encPair_apply, List.length_append, length_frame,
      encUnary_apply, List.length_replicate]
    omega
  have hg : U.2.length ≤ (encQuantumCircuit U).length := by
    simp only [encPair_apply, List.length_append, length_frame]
    exact (length_encList_ge_const encGateCode U.2).trans (by omega)
  exact ⟨hw, hg⟩

theorem length_mem_condUniversalTMRunFor_le {P y out : List Bool} {s : ℕ}
    (h : out ∈ condUniversalTMRunFor P y s) : out.length ≤ s :=
  length_mem_universalTMRunFor_le h

theorem computableInPolyTime_shiftGateCode {α : Type} {enc : α ↪ List Bool}
    {off : α → ℕ} {g : α → GateCode}
    (hoff : ComputableInPolyTime off enc encUnary)
    (hg : ComputableInPolyTime g enc encGateCode) :
    ComputableInPolyTime (fun a => GateCode.shift (off a) (g a)) enc encGateCode := by
  have hb : ComputableInPolyTime (fun a => (g a).1) enc encBool := hg.fst'
  have ht : ComputableInPolyTime (fun a => (g a).2.1 + off a) enc encUnary :=
    hg.snd'.fst'.unary_add' hoff
  have hcs0 : ComputableInPolyTime (fun a => (g a).2.2) enc (encList encUnary) := hg.snd'.snd'
  have hcs : ComputableInPolyTime (fun a => (g a).2.2.map (· + off a)) enc (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput hcs0 ?_
    exact (ComputableInPolyTime.snd enc encUnary).unary_add' (hoff.comp (.fst enc encUnary))
  exact (hb.prod (ht.prod hcs)).of_enc_eq fun a => by rfl

theorem computableInPolyTime_parCopiesCodes {α : Type} {enc : α ↪ List Bool}
    {o w S : α → ℕ} {C : α → List GateCode}
    (ho : ComputableInPolyTime o enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary)
    (hS : ComputableInPolyTime S enc encUnary)
    (hC : ComputableInPolyTime C enc (encList encGateCode)) :
    ComputableInPolyTime (fun a => parCopiesCodes (o a) (w a) (S a) (C a))
      enc (encList encGateCode) := by
  have hrng := ComputableInPolyTime.range.comp hS
  have hflat := ComputableInPolyTime.flatMapWithInput
      (f := fun a s => (C a).map fun g => GateCode.shift (o a + s * w a) g) hrng (by
      have ha := ComputableInPolyTime.fst enc encUnary
      have hs := ComputableInPolyTime.snd enc encUnary
      have hC' : ComputableInPolyTime (fun p : α × ℕ => C p.1)
          (encPair enc encUnary) (encList encGateCode) := hC.comp ha
      have hmap : ComputableInPolyTime
          (fun p : α × ℕ => (C p.1).map fun g => GateCode.shift (o p.1 + p.2 * w p.1) g)
          (encPair enc encUnary) (encList encGateCode) := by
        refine ComputableInPolyTime.mapWithInput hC' ?_
        have hp := ComputableInPolyTime.fst (encPair enc encUnary) encGateCode
        have hg := ComputableInPolyTime.snd (encPair enc encUnary) encGateCode
        have hoff : ComputableInPolyTime (fun q : (α × ℕ) × GateCode =>
            o q.1.1 + q.1.2 * w q.1.1) (encPair (encPair enc encUnary) encGateCode) encUnary :=
          (ho.comp (ha.comp hp)).unary_add' ((hs.comp hp).unary_mul' (hw.comp (ha.comp hp)))
        exact computableInPolyTime_shiftGateCode hoff hg
      exact hmap)
  exact hflat.of_enc_eq fun _ => rfl

theorem computableInPolyTime_swapCodes {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun a => swapCodes (q a)) enc (encList encGateCode) := by
  have h0 : ComputableInPolyTime (fun a => (false, q a, [0])) enc encGateCode :=
    (ComputableInPolyTime.const false).prod (hq.prod (ComputableInPolyTime.const [0]))
  have h1 : ComputableInPolyTime (fun a => (false, 0, [q a])) enc encGateCode :=
    (ComputableInPolyTime.const false).prod ((ComputableInPolyTime.const 0).prod
      ((ComputableInPolyTime.cons encUnary).comp (hq.prod (ComputableInPolyTime.const []))))
  have h01 := (ComputableInPolyTime.cons encGateCode).comp
    (h0.prod ((ComputableInPolyTime.cons encGateCode).comp
      (h1.prod (ComputableInPolyTime.const []))))
  have h012 := (ComputableInPolyTime.cons encGateCode).comp (h1.prod h01)
  exact h012.of_enc_eq fun a => by
    simp [swapCodes, swapWireCodes]

/-- Copy `count` contiguous `blockLen`-bit inputs starting at `srcBase` to `blockLen`-bit prefixes
of `stride`-sized blocks starting at `dstBase`. -/
@[expose] def copyBlocksCodes (srcBase dstBase stride blockLen count : ℕ) : List GateCode :=
  (List.range count).flatMap fun s =>
    (List.range blockLen).map fun i =>
      (false, dstBase + s * stride + i, [srcBase + s * blockLen + i])

theorem computableInPolyTime_copyBlocksCodes {α : Type} {enc : α ↪ List Bool}
    {srcBase dstBase stride blockLen count : α → ℕ}
    (hsrc : ComputableInPolyTime srcBase enc encUnary)
    (hdst : ComputableInPolyTime dstBase enc encUnary)
    (hstr : ComputableInPolyTime stride enc encUnary)
    (hblk : ComputableInPolyTime blockLen enc encUnary)
    (hcnt : ComputableInPolyTime count enc encUnary) :
    ComputableInPolyTime
      (fun a => copyBlocksCodes (srcBase a) (dstBase a) (stride a) (blockLen a) (count a))
      enc (encList encGateCode) := by
  have hrng1 := ComputableInPolyTime.range.comp hcnt
  have hflat := ComputableInPolyTime.flatMapWithInput
      (f := fun a s => (List.range (blockLen a)).map fun i =>
        (false, dstBase a + s * stride a + i, [srcBase a + s * blockLen a + i])) hrng1 (by
    have ha := ComputableInPolyTime.fst enc encUnary
    have hs := ComputableInPolyTime.snd enc encUnary
    have hrng2 : ComputableInPolyTime (fun p : α × ℕ => List.range (blockLen p.1))
        (encPair enc encUnary) (encList encUnary) :=
      ComputableInPolyTime.range.comp (hblk.comp ha)
    have hmap : ComputableInPolyTime
        (fun p : α × ℕ => (List.range (blockLen p.1)).map fun i =>
          (false, dstBase p.1 + p.2 * stride p.1 + i,
            [srcBase p.1 + p.2 * blockLen p.1 + i]))
        (encPair enc encUnary) (encList encGateCode) := by
      refine ComputableInPolyTime.mapWithInput hrng2 ?_
      have hp := ComputableInPolyTime.fst (encPair enc encUnary) encUnary
      have hi := ComputableInPolyTime.snd (encPair enc encUnary) encUnary
      have ha' := ha.comp hp
      have hs' := hs.comp hp
      have ht : ComputableInPolyTime (fun q : (α × ℕ) × ℕ =>
          dstBase q.1.1 + q.1.2 * stride q.1.1 + q.2)
          (encPair (encPair enc encUnary) encUnary) encUnary :=
        ((hdst.comp ha').unary_add' (hs'.unary_mul' (hstr.comp ha'))).unary_add' hi
      have hc : ComputableInPolyTime (fun q : (α × ℕ) × ℕ =>
          srcBase q.1.1 + q.1.2 * blockLen q.1.1 + q.2)
          (encPair (encPair enc encUnary) encUnary) encUnary :=
        ((hsrc.comp ha').unary_add' (hs'.unary_mul' (hblk.comp ha'))).unary_add' hi
      have hcs :=
        (ComputableInPolyTime.cons encUnary).comp (hc.prod (ComputableInPolyTime.const []))
      exact ((ComputableInPolyTime.const false).prod (ht.prod hcs)).of_enc_eq fun _ => rfl
    exact hmap)
  exact hflat.of_enc_eq fun _ => rfl

theorem isClassical_copyBlocksCodes {N srcBase dstBase stride blockLen count : ℕ}
    (hsrc_dst : srcBase + count * blockLen ≤ dstBase) (hblk_str : blockLen ≤ stride)
    (hdstN : dstBase + count * stride ≤ N) :
    IsClassical N (copyBlocksCodes srcBase dstBase stride blockLen count) := by
  intro g hg
  simp only [copyBlocksCodes, List.mem_flatMap, List.mem_range, List.mem_map] at hg
  obtain ⟨s, hs, i, hi, rfl⟩ := hg
  have hsb : s * blockLen + blockLen ≤ count * blockLen := by
    have := Nat.mul_le_mul_right blockLen (show s + 1 ≤ count by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  have hss : s * stride + stride ≤ count * stride := by
    have := Nat.mul_le_mul_right stride (show s + 1 ≤ count by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true]
    omega
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> omega

theorem target_ge_copyBlocksCodes {srcBase dstBase stride blockLen count : ℕ} :
    ∀ g ∈ copyBlocksCodes srcBase dstBase stride blockLen count, dstBase ≤ g.target := by
  intro g hg
  simp only [copyBlocksCodes, List.mem_flatMap, List.mem_range, List.mem_map] at hg
  obtain ⟨s, _, i, _, rfl⟩ := hg
  simp [GateCode.target]
  omega

theorem nodup_targets_copyBlocksCodes {srcBase dstBase stride blockLen count : ℕ}
    (hblk : blockLen ≤ stride) :
    ((copyBlocksCodes srcBase dstBase stride blockLen count).map GateCode.target).Nodup := by
  unfold copyBlocksCodes
  rw [List.map_flatMap]
  refine List.nodup_flatMap.mpr ⟨fun s _ => ?_, ?_⟩
  · rw [List.map_map]
    refine List.nodup_range.map fun i j h => ?_
    simp only [Function.comp_apply, GateCode.target] at h
    omega
  · refine List.nodup_range.pairwise_of_forall_ne fun s _ s' _ hne t ht1 ht2 => ?_
    simp only [List.mem_map, List.mem_range] at ht1 ht2
    obtain ⟨g1, ⟨i, hi, rfl⟩, rfl⟩ := ht1
    obtain ⟨g2, ⟨i', hi', rfl⟩, heq⟩ := ht2
    simp only [GateCode.target] at heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : s * stride + stride ≤ s' * stride := by
        have := Nat.mul_le_mul_right stride (show s + 1 ≤ s' by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        exact this
      omega
    · have : s' * stride + stride ≤ s * stride := by
        have := Nat.mul_le_mul_right stride (show s' + 1 ≤ s by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        exact this
      omega

theorem readBit_classicalRun_copyBlocksCodes {N srcBase dstBase stride blockLen count : ℕ}
    (hsrc_dst : srcBase + count * blockLen ≤ dstBase) (hblk_str : blockLen ≤ stride)
    (hdstN : dstBase + count * stride ≤ N) (X : Fin N → Bool)
    (hzero : ∀ s < count, ∀ i < blockLen, readBit X (dstBase + s * stride + i) = false) :
    (∀ s < count, ∀ i < blockLen,
      readBit (classicalRun (copyBlocksCodes srcBase dstBase stride blockLen count) X)
        (dstBase + s * stride + i) = readBit X (srcBase + s * blockLen + i)) ∧
    (∀ q, (∀ s < count, ∀ i < blockLen, q ≠ dstBase + s * stride + i) →
      readBit (classicalRun (copyBlocksCodes srcBase dstBase stride blockLen count) X) q =
        readBit X q) := by
  have hnodup := nodup_targets_copyBlocksCodes (srcBase := srcBase) (dstBase := dstBase)
    (count := count) hblk_str
  have hnoread : ∀ g ∈ copyBlocksCodes srcBase dstBase stride blockLen count,
      ∀ g' ∈ copyBlocksCodes srcBase dstBase stride blockLen count, g.target ∉ g'.controls := by
    intro g hg g' hg'
    simp only [copyBlocksCodes, List.mem_flatMap, List.mem_range, List.mem_map] at hg hg'
    obtain ⟨s, _, i, _, rfl⟩ := hg
    obtain ⟨s', hs', i', hi', rfl⟩ := hg'
    have hs'b : s' * blockLen + blockLen ≤ count * blockLen := by
      have := Nat.mul_le_mul_right blockLen (show s' + 1 ≤ count by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    simp only [GateCode.target, GateCode.controls, List.mem_singleton]
    omega
  refine ⟨fun s hs i hi => ?_, fun q hq => ?_⟩
  · have hg_mem : ((false, dstBase + s * stride + i,
        [srcBase + s * blockLen + i]) : GateCode) ∈
        copyBlocksCodes srcBase dstBase stride blockLen count :=
      List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs,
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩
    have hlt : ∀ g ∈ copyBlocksCodes srcBase dstBase stride blockLen count, g.target < N := by
      intro g hg
      simp only [copyBlocksCodes, List.mem_flatMap, List.mem_range, List.mem_map] at hg
      obtain ⟨s', hs', i', hi', rfl⟩ := hg
      have := Nat.mul_le_mul_right stride (show s' + 1 ≤ count by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      simp [GateCode.target]
      omega
    have hmem := readBit_classicalRun_of_mem hlt hnodup hnoread X hg_mem
    simpa [GateCode.target, GateCode.controls, hzero s hs i hi] using hmem
  · refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
    simp only [copyBlocksCodes, List.mem_flatMap, List.mem_range, List.mem_map] at hg
    obtain ⟨s, hs, i, hi, rfl⟩ := hg
    exact (hq s hs i hi).symm

/-! ### Section 2: First-True Pair Selector Gadget (`firstTrueSelectCodes`) -/

/-- Step `s` of `firstTrueSelectCodes`: takes `confQ` and `ansQ` (read-only), updates scratch
flag `found`, temporary `takeBase + s`, and accumulator `res` to equal `ansQ` for the smallest
`s` with `confQ s = true`. -/
@[expose] def firstTrueStepCodes (confQ ansQ : ℕ → ℕ) (res found takeBase s : ℕ) :
    List GateCode :=
  [(false, found, []),
   (false, takeBase + s, [confQ s, found]),
   (false, found, []),
   (false, res, [takeBase + s, ansQ s]),
   (false, found, [takeBase + s])]

/-- Reversible classical selector picking `ansQ s₀` for the least `s₀ < S` with `confQ s₀ = true`,
storing it into `res`. -/
@[expose] def firstTrueSelectCodes (confQ ansQ : ℕ → ℕ) (res found takeBase S : ℕ) :
    List GateCode :=
  (List.range S).flatMap (firstTrueStepCodes confQ ansQ res found takeBase)

theorem target_ge_firstTrueSelectCodes {confQ ansQ : ℕ → ℕ} {res found takeBase S : ℕ}
    (hres : res ≤ found) (hfound : found < takeBase) :
    ∀ g ∈ firstTrueSelectCodes confQ ansQ res found takeBase S, res ≤ g.target := by
  intro g hg
  simp only [firstTrueSelectCodes, firstTrueStepCodes, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain ⟨s, _, rfl | rfl | rfl | rfl | rfl⟩ := hg <;> simp [GateCode.target] <;> omega

theorem isClassical_firstTrueSelectCodes {N : ℕ} {confQ ansQ : ℕ → ℕ} {res found takeBase S : ℕ}
    (hconf : ∀ s < S, confQ s < res) (hans : ∀ s < S, ansQ s < res)
    (hfound : res < found) (htake : found < takeBase) (hN : takeBase + S ≤ N) :
    IsClassical N (firstTrueSelectCodes confQ ansQ res found takeBase S) := by
  intro g hg
  simp only [firstTrueSelectCodes, firstTrueStepCodes, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain ⟨s, hs, rfl | rfl | rfl | rfl | rfl⟩ := hg
  · exact ⟨rfl, by simp, by simp, by simp; omega⟩
  · have hc := hconf s hs
    exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
  · exact ⟨rfl, by simp, by simp, by simp; omega⟩
  · have ha := hans s hs
    exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
  · exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩

theorem readBit_classicalRun_firstTrueStepCodes {N : ℕ} {confQ ansQ : ℕ → ℕ}
    {res found takeBase s : ℕ} (hconf : confQ s < res) (hans : ansQ s < res)
    (hfound : res < found) (htake : found < takeBase) (hN : takeBase + s < N)
    (X : Fin N → Bool) (htake0 : readBit X (takeBase + s) = false)
    (hres0 : readBit X found = false → readBit X res = false) :
    let X' := classicalRun (firstTrueStepCodes confQ ansQ res found takeBase s) X
    (∀ q < res, readBit X' q = readBit X q) ∧
    (∀ t, s < t → readBit X' (takeBase + t) = readBit X (takeBase + t)) ∧
    readBit X' found = (readBit X found || readBit X (confQ s)) ∧
    readBit X' res =
      (if readBit X found = false ∧ readBit X (confQ s) = true then readBit X (ansQ s)
       else readBit X res) := by
  intro X'
  set X1 := classicalStep (false, found, []) X
  set X2 := classicalStep (false, takeBase + s, [confQ s, found]) X1
  set X3 := classicalStep (false, found, []) X2
  set X4 := classicalStep (false, res, [takeBase + s, ansQ s]) X3
  set X5 := classicalStep (false, found, [takeBase + s]) X4
  have hX' : X' = X5 := by
    simp only [X', firstTrueStepCodes, classicalRun_cons, classicalRun_nil,
      X1, X2, X3, X4, X5]
  have hlt1 : found < N := by omega
  have hlt2 : takeBase + s < N := by omega
  have hlt3 : res < N := by omega
  have hc1 : ∀ q, q ≠ found → readBit X1 q = readBit X q := fun q hq => by
    simp [X1, readBit_classicalStep, hq]
  have hf1 : readBit X1 found = !(readBit X found) := by
    simp [X1, readBit_classicalStep, hlt1]
  have hc2 : ∀ q, q ≠ takeBase + s → readBit X2 q = readBit X1 q := fun q hq => by
    simp [X2, readBit_classicalStep, hq]
  have ht2 : readBit X2 (takeBase + s) = (readBit X (confQ s) && !(readBit X found)) := by
    simp only [X2, readBit_classicalStep, hlt2, GateCode.controls, List.all_cons, List.all_nil,
      Bool.and_true]
    rw [hc1 _ (by omega), htake0, hc1 _ (by omega), hf1]
    simp
  have hc3 : ∀ q, q ≠ found → readBit X3 q = readBit X2 q := fun q hq => by
    simp [X3, readBit_classicalStep, hq]
  have hf3 : readBit X3 found = readBit X found := by
    simp only [X3, readBit_classicalStep, hlt1, GateCode.controls, List.all_nil]
    rw [hc2 _ (by omega), hf1]
    simp
  have hc4 : ∀ q, q ≠ res → readBit X4 q = readBit X3 q := fun q hq => by
    simp [X4, readBit_classicalStep, hq]
  have hr4 : readBit X4 res =
      (readBit X res ^^ ((readBit X (confQ s) && !(readBit X found)) && readBit X (ansQ s))) := by
    simp only [X4, readBit_classicalStep, hlt3, GateCode.controls, List.all_cons, List.all_nil,
      Bool.and_true]
    rw [hc3 _ (by omega), hc2 _ (by omega), hc1 _ (by omega),
      hc3 _ (by omega), ht2,
      hc3 _ (by omega), hc2 _ (by omega), hc1 _ (by omega)]
    simp
  have hc5 : ∀ q, q ≠ found → readBit X5 q = readBit X4 q := fun q hq => by
    simp [X5, readBit_classicalStep, hq]
  have hf5 : readBit X5 found =
      (readBit X found ^^ (readBit X (confQ s) && !(readBit X found))) := by
    simp only [X5, readBit_classicalStep, hlt1, GateCode.controls, List.all_cons, List.all_nil,
      Bool.and_true]
    rw [hc4 _ (by omega), hf3, hc4 _ (by omega), hc3 _ (by omega), ht2]
    simp
  rw [hX']
  refine ⟨fun q hq => ?_, fun t ht => ?_, ?_, ?_⟩
  · rw [hc5 q (by omega), hc4 q (by omega), hc3 q (by omega), hc2 q (by omega), hc1 q (by omega)]
  · rw [hc5 _ (by omega), hc4 _ (by omega), hc3 _ (by omega), hc2 _ (by omega), hc1 _ (by omega)]
  · rw [hf5]
    cases readBit X found <;> cases readBit X (confQ s) <;> rfl
  · rw [hc5 res (by omega), hr4]
    by_cases hxf : readBit X found = false
    · have hxr := hres0 hxf
      cases readBit X (confQ s) <;> simp [hxf, hxr]
    · have hxt : readBit X found = true := Bool.eq_true_of_not_eq_false hxf
      simp [hxt]

theorem readBit_classicalRun_firstTrueSelectCodes {N : ℕ} {confQ ansQ : ℕ → ℕ}
    {res found takeBase S : ℕ} (hconf : ∀ s < S, confQ s < res) (hans : ∀ s < S, ansQ s < res)
    (hfound : res < found) (htake : found < takeBase) (hN : takeBase + S ≤ N)
    (X : Fin N → Bool) (hres0 : readBit X res = false) (hfound0 : readBit X found = false)
    (htake0 : ∀ s < S, readBit X (takeBase + s) = false) {s₀ : ℕ} (hs₀ : s₀ < S)
    (hgood : readBit X (confQ s₀) = true)
    (hagree : ∀ s < S, readBit X (confQ s) = true → readBit X (ansQ s) = readBit X (ansQ s₀)) :
    readBit (classicalRun (firstTrueSelectCodes confQ ansQ res found takeBase S) X) res =
      readBit X (ansQ s₀) := by
  have hloop : ∀ m ≤ S,
      let Y := classicalRun ((List.range m).flatMap
        (firstTrueStepCodes confQ ansQ res found takeBase)) X
      (∀ q < res, readBit Y q = readBit X q) ∧
      (∀ t, m ≤ t → t < S → readBit Y (takeBase + t) = false) ∧
      (readBit Y found = decide (∃ s < m, readBit X (confQ s) = true)) ∧
      (if _ : ∃ s < m, readBit X (confQ s) = true then readBit Y res = readBit X (ansQ s₀)
       else readBit Y res = false) := by
    intro m hm
    induction m with
    | zero =>
      dsimp only
      rw [List.range_zero, List.flatMap_nil, classicalRun_nil]
      refine ⟨fun _ _ => rfl, fun t _ ht => htake0 t ht, ?_, ?_⟩
      · simp [hfound0]
      · simp [hres0]
    | succ m ih =>
      obtain ⟨ih_lt, ih_take, ih_found, ih_res⟩ := ih (Nat.le_of_lt hm)
      set Ym := classicalRun ((List.range m).flatMap
        (firstTrueStepCodes confQ ansQ res found takeBase)) X
      have hstep_eq :
          classicalRun ((List.range (m + 1)).flatMap
            (firstTrueStepCodes confQ ansQ res found takeBase)) X =
            classicalRun (firstTrueStepCodes confQ ansQ res found takeBase m) Ym := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append]
      rw [hstep_eq]
      have hres_ym : readBit Ym found = false → readBit Ym res = false := fun hff => by
        have hnex : ¬∃ s < m, readBit X (confQ s) = true := by
          rw [ih_found] at hff
          simpa using hff
        rwa [dite_eq_right hnex] at ih_res
      obtain ⟨hs_lt, hs_take, hs_found, hs_res⟩ := readBit_classicalRun_firstTrueStepCodes
        (hconf m hm) (hans m hm) hfound htake (by omega) Ym (ih_take m le_rfl hm) hres_ym
      refine ⟨fun q hq => (hs_lt q hq).trans (ih_lt q hq),
        fun t ht1 ht2 => (hs_take t (by omega)).trans (ih_take t (by omega) ht2), ?_, ?_⟩
      · rw [hs_found, ih_found, ih_lt _ (hconf m hm)]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (⟨s, hs, hcs⟩ | hm_true)
          · exact ⟨s, by omega, hcs⟩
          · exact ⟨m, Nat.lt_succ_self m, hm_true⟩
        · rintro ⟨s, hs, hcs⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
          · exact Or.inl ⟨s, hlt, hcs⟩
          · exact Or.inr hcs
      · by_cases hex_prev : ∃ s < m, readBit X (confQ s) = true
        · have hex_next : ∃ s < m + 1, readBit X (confQ s) = true := by
            obtain ⟨s, hs, hcs⟩ := hex_prev
            exact ⟨s, by omega, hcs⟩
          rw [dite_eq_left hex_next]
          rw [dite_eq_left hex_prev] at ih_res
          have hf_t : readBit Ym found = true := by rw [ih_found]; simp [hex_prev]
          rw [hs_res]
          simp [hf_t, ih_res]
        · rw [dite_eq_right hex_prev] at ih_res
          have hf_f : readBit Ym found = false := by rw [ih_found]; simp [hex_prev]
          by_cases hcm : readBit X (confQ m) = true
          · have hex_next : ∃ s < m + 1, readBit X (confQ s) = true := ⟨m, Nat.lt_succ_self m, hcm⟩
            rw [dite_eq_left hex_next, hs_res]
            have hc_ym : readBit Ym (confQ m) = true := by rw [ih_lt _ (hconf m hm), hcm]
            simp only [hf_f, hc_ym, and_self, ↓reduceIte]
            rw [ih_lt _ (hans m hm)]
            exact hagree m hm hcm
          · have hex_next : ¬∃ s < m + 1, readBit X (confQ s) = true := by
              rintro ⟨s, hs, hcs⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
              · exact hex_prev ⟨s, hlt, hcs⟩
              · exact hcm hcs
            rw [dite_eq_right hex_next, hs_res]
            have hc_ym : readBit Ym (confQ m) ≠ true := by rw [ih_lt _ (hconf m hm)]; exact hcm
            simp [hf_f, hc_ym, ih_res]
  obtain ⟨_, _, _, hfinal⟩ := hloop S le_rfl
  rw [dite_eq_left ⟨s₀, hs₀, hgood⟩] at hfinal
  exact hfinal

/-! ### Section 3: Main Theorem — Constant `Qic^t` Implies `BQP` -/

private theorem two_mul_nat_lt_two_pow_add_two (S : ℕ) : (S : ℝ) < (2 : ℝ) ^ S := by
  exact_mod_cast Nat.lt_two_pow_self (n := S)

private theorem error_bound_union_const (S : ℕ) {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2) :
    (S : ℝ) * (1 - 2 * δ₀ ^ 2) ^ (Nat.ceil (1 / (2 * δ₀ ^ 2)) * (S + 3)) ≤ 1 / 8 := by
  have hdec := one_sub_two_mul_sq_pow_le_inv_two_pow hδ0 hδ1 (S + 3)
  have hmul : (S : ℝ) * (1 - 2 * δ₀ ^ 2) ^ (Nat.ceil (1 / (2 * δ₀ ^ 2)) * (S + 3)) ≤
      (S : ℝ) * ((2 : ℝ) ^ (S + 3))⁻¹ :=
    mul_le_mul_of_nonneg_left hdec (Nat.cast_nonneg S)
  have hS : (S : ℝ) ≤ (2 : ℝ) ^ S := (two_mul_nat_lt_two_pow_add_two S).le
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (S + 3) := by positivity
  calc (S : ℝ) * (1 - 2 * δ₀ ^ 2) ^ (Nat.ceil (1 / (2 * δ₀ ^ 2)) * (S + 3))
      ≤ (S : ℝ) * ((2 : ℝ) ^ (S + 3))⁻¹ := hmul
    _ ≤ (2 : ℝ) ^ S * ((2 : ℝ) ^ (S + 3))⁻¹ :=
      mul_le_mul_of_nonneg_right hS (inv_nonneg.mpr h2pos.le)
    _ = 1 / 8 := by
      rw [pow_add]
      have h2S : (2 : ℝ) ^ S ≠ 0 := by positivity
      field_simp [h2S]
      norm_num

private theorem computableInPolyTime_evalListMem {α : Type} {enc : α ↪ List Bool}
    (xs : List (List Bool)) {y : α → List Bool} (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a => decide (y a ∈ xs)) enc encBool := by
  induction xs with
  | nil => exact (ComputableInPolyTime.const (encOut := encBool) false).of_enc_eq fun _ => by simp
  | cons u us ih =>
    have heq : ComputableInPolyTime (fun a => decide (y a = u)) enc encBool :=
      hy.decide_eq' (.const u)
    exact (ComputableInPolyTime.bool_or.comp (heq.prod ih)).of_enc_eq fun a =>
      congrArg encBool (by simp [Function.comp_apply, List.mem_cons])

private theorem computableInPolyTime_simQueryConcat {W K t : ℕ → ℕ}
    (hW : ComputableInPolyTime W encUnary encUnary)
    (hK : ComputableInPolyTime K encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (Ps : List (List Bool)) :
    ComputableInPolyTime (fun p : ℕ × List Bool =>
      (Ps.map fun P =>
        simQueryInp (W p.1) (K p.1)
          (parseSimCircuit P p.2 (t p.1) (max 2 p.1) (W p.1) (K p.1)).2 p.2).flatten)
      (encPair encUnary encBits) encBits := by
  let encP := encPair encUnary encBits
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encP encUnary := .fst _ _
  have hy : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) encP encBits := .snd _ _
  have hW' := hW.comp hn
  have hK' := hK.comp hn
  have ht' := ht.comp hn
  have h2lt : ComputableInPolyTime (fun p : ℕ × List Bool => decide (2 < p.1)) encP encBool :=
    ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 2).prod hn)
  have hreq : ComputableInPolyTime (fun p : ℕ × List Bool => max 2 p.1) encP encUnary :=
    (ComputableInPolyTime.ite' h2lt hn (.const 2)).of_enc_eq fun p => by
      by_cases h : 2 < p.1
      · simp [h, max_eq_right h.le]
      · simp [h, max_eq_left (Nat.le_of_not_lt h)]
  induction Ps with
  | nil => exact (ComputableInPolyTime.const (encOut := encBits) []).of_enc_eq fun _ => by simp
  | cons P rest ih =>
    have hparse := computableInPolyTime_parseSimCircuit (.const P) hy ht' hreq hW' hK'
    have hgs : ComputableInPolyTime (fun p : ℕ × List Bool =>
        (parseSimCircuit P p.2 (t p.1) (max 2 p.1) (W p.1) (K p.1)).2)
        encP (encList encGateCode) :=
      hparse.snd'
    have hq := computableInPolyTime_simQueryInp hW' hK' hgs hy
    exact (ComputableInPolyTime.bitsAppend hq ih).of_enc_eq fun _ => rfl

private theorem length_simQueryConcat (W K t : ℕ → ℕ) (Ps : List (List Bool)) (n : ℕ)
    (y : List Bool) :
    ((Ps.map fun P =>
      simQueryInp (W n) (K n)
        (parseSimCircuit P y (t n) (max 2 n) (W n) (K n)).2 y).flatten).length =
      Ps.length * scBase (W n) (K n) := by
  induction Ps with
  | nil => simp
  | cons P rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_simQueryInp, ih, Nat.succ_mul]
    omega

private theorem getD_simQueryConcat_eq {W K t : ℕ → ℕ} {Ps : List (List Bool)} {n : ℕ}
    {y : List Bool} {s : ℕ} (hs : s < Ps.length) {i : ℕ} (hi : i < scBase (W n) (K n)) :
    ((Ps.map fun P =>
      simQueryInp (W n) (K n)
        (parseSimCircuit P y (t n) (max 2 n) (W n) (K n)).2 y).flatten).getD
        (s * scBase (W n) (K n) + i) false =
      (simQueryInp (W n) (K n)
        (parseSimCircuit (Ps[s]) y (t n) (max 2 n) (W n) (K n)).2 y).getD i false := by
  induction Ps generalizing s with
  | nil => simp at hs
  | cons P rest ih =>
    cases s with
    | zero =>
      simp only [List.map_cons, List.flatten_cons, zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [length_simQueryInp, hi])]
    | succ s =>
      have hs' : s < rest.length := by simpa using hs
      have hhd_len : (simQueryInp (W n) (K n)
          (parseSimCircuit P y (t n) (max 2 n) (W n) (K n)).2 y).length = scBase (W n) (K n) :=
        length_simQueryInp _ _ _ _
      simp only [List.map_cons, List.flatten_cons, List.getElem_cons_succ, Nat.succ_mul]
      rw [show (s * scBase (W n) (K n) + scBase (W n) (K n) + i) =
          scBase (W n) (K n) + (s * scBase (W n) (K n) + i) by omega,
        List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp only [hhd_len, Nat.add_sub_cancel_left]
      rw [← List.getD_eq_getElem?_getD]
      exact ih hs'

private theorem stage12_acceptProb {S W K r base w₀ outBuf o₁ o₂ res found takeBase N : ℕ}
    (hw₀_eq : w₀ = simQueryWidth W K r)
    (hbase_le : base ≤ w₀) (hw₀_pos : 0 < w₀)
    (hout_o₁ : outBuf + S * base ≤ o₁) (ho₁_o₂ : o₁ + S * w₀ ≤ o₂)
    (ho₂_res : o₂ + S * w₀ ≤ res) (hres_found : res < found)
    (hfound_take : found < takeBase) (htake_N : takeBase + S ≤ N)
    (X1 : Fin N → Bool) (prepOut : List Bool) (inp : Fin S → List Bool) (ansBit : Bool)
    (hprep : ∀ (s : Fin S) (i : ℕ), i < base →
      prepOut.getD (s.1 * base + i) false = (inp s).getD i false)
    (hinp_len : ∀ s : Fin S, (inp s).length ≤ base)
    (hX1_buf : ∀ idx < S * base, readBit X1 (outBuf + idx) = prepOut.getD idx false)
    (hX1_ge : ∀ q, o₂ ≤ q → readBit X1 q = false)
    (hX1_blk1 : ∀ s : Fin S,
      X1 ∘ parBlock o₁ w₀ S N (by omega) s = inputState w₀ (inp s))
    (goodConf : Fin S → Bool) (err : ℝ) (herr0 : 0 ≤ err)
    (hconf_err : ∀ s : Fin S,
      (if goodConf s then acceptProb w₀ (simConfCodes W K r) (inp s)
       else 1 - acceptProb w₀ (simConfCodes W K r) (inp s)) ≥ 1 - err)
    (hM_ne : ∃ s₀ : Fin S, goodConf s₀ = true)
    (hans_err : ∀ s : Fin S, goodConf s = true →
      (if ansBit then acceptProb w₀ (simAnsCodes W K r) (inp s)
       else 1 - acceptProb w₀ (simAnsCodes W K r) (inp s)) ≥ 1 - err)
    (hr_err : (S : ℝ) * err ≤ 1 / 8) :
    (2 / 3 : ℝ) ≤
      measureProb (Circuit.eval (Circuit.ofCodes N
        (parCopiesCodes o₁ w₀ S (simConfCodes W K r) ++
          (copyBlocksCodes outBuf o₂ w₀ base S ++
           parCopiesCodes o₂ w₀ S (simAnsCodes W K r) ++
           firstTrueSelectCodes (fun s => o₁ + s * w₀) (fun s => o₂ + s * w₀)
             res found takeBase S))) (ket X1))
        (univ.filter fun Z : Fin N → Bool => Z ⟨res, by omega⟩ = ansBit) := by
  let confQ (s : ℕ) : ℕ := o₁ + s * w₀
  let ansQ (s : ℕ) : ℕ := o₂ + s * w₀
  let stage1 := parCopiesCodes o₁ w₀ S (simConfCodes W K r)
  let stage2_blk2 := copyBlocksCodes outBuf o₂ w₀ base S
  let stage2_ans := parCopiesCodes o₂ w₀ S (simAnsCodes W K r)
  let stage2_sel := firstTrueSelectCodes confQ ansQ res found takeBase S
  let stage2 := stage2_blk2 ++ stage2_ans ++ stage2_sel
  have hmul_w : ∀ s < S, s * w₀ + w₀ ≤ S * w₀ := fun s hs => by
    have := Nat.mul_le_mul_right w₀ (show s + 1 ≤ S by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  have hpar1 := measureProb_parallel_copies (o := o₁) (w := w₀) (S := S) (N := N)
    hw₀_pos (by omega) (hw₀_eq ▸ wellFormed_simConfCodes W K r) X1 inp hX1_blk1 goodConf hconf_err
  let M : Finset (Fin S) := univ.filter fun s => goodConf s = true
  obtain ⟨s₀, hs₀⟩ := hM_ne
  have hs₀M : s₀ ∈ M := mem_filter.mpr ⟨mem_univ _, hs₀⟩
  have hsupp1 : ∀ Y : Fin N → Bool, (∃ j : Fin N, o₂ ≤ j.1 ∧ Y j = true) →
      (Circuit.eval (Circuit.ofCodes N stage1) (ket X1)).ofLp Y = 0 := by
    intro Y ⟨j, hj, hYt⟩
    refine hpar1.1 Y ⟨j, fun p heq => ?_, ?_⟩
    · have hv := congrArg Fin.val heq
      rw [parBlocksEmb_apply_val] at hv
      have := hmul_w p.1.1 p.1.2
      omega
    · rw [hYt]; have := hX1_ge j.1 hj; rw [readBit_fin] at this; simp [this]
  let S1 : Finset (Fin N → Bool) :=
    univ.filter fun Y : Fin N → Bool =>
      AgreeOff (parBlocksEmb o₁ w₀ S N (by omega)) Y X1 ∧
      ∀ s : Fin S, Y (parBlock o₁ w₀ S N (by omega) s ⟨0, hw₀_pos⟩) = goodConf s
  have hS1_zero : ∀ Y ∈ S1, ∀ j : Fin N, o₂ ≤ j.1 → Y j = false := by
    intro Y hY j hj
    have hag := (mem_filter.mp hY).2.1 j fun p heq => by
      have hv := congrArg Fin.val heq
      rw [parBlocksEmb_apply_val] at hv
      have := hmul_w p.1.1 p.1.2
      omega
    rw [hag]; have := hX1_ge j.1 hj; rwa [readBit_fin] at this
  have hSw : 0 < S * w₀ := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) s₀.2) hw₀_pos
  have htgt2 : ∀ g ∈ stage2, o₂ ≤ g.target := by
    intro g hg
    simp only [stage2, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact target_ge_copyBlocksCodes g hg
    · exact target_ge_parCopiesCodes g hg
    · exact (le_of_lt (by omega : o₂ < res)).trans
        (target_ge_firstTrueSelectCodes (by omega) (by omega) g hg)
  have hstage2_ans_prob : ∀ Y ∈ S1, 1 - (S : ℝ) * err ≤
      measureProb (Circuit.eval (Circuit.ofCodes N stage2) (ket Y))
        (univ.filter fun Z : Fin N → Bool => Z ⟨res, by omega⟩ = ansBit) := by
    intro Y hY
    have hY_ag := (mem_filter.mp hY).2.1
    have hY_conf := (mem_filter.mp hY).2.2
    have hY_ge : ∀ q, o₂ ≤ q → readBit Y q = false := fun q hq => by
      by_cases hqN : q < N
      · rw [readBit_of_lt _ hqN]; exact hS1_zero Y hY ⟨q, hqN⟩ hq
      · exact readBit_of_le _ (Nat.le_of_not_lt hqN)
    have hY_buf : ∀ idx < S * base, readBit Y (outBuf + idx) = prepOut.getD idx false :=
      fun idx hidx => by
        have hnotin : ∀ p : Fin S × Fin w₀,
            parBlocksEmb o₁ w₀ S N (by omega) p ≠ ⟨outBuf + idx, by omega⟩ := by
          intro p heq; have hv := congrArg Fin.val heq
          rw [parBlocksEmb_apply_val] at hv; dsimp only at hv; omega
        have hag := hY_ag ⟨outBuf + idx, by omega⟩ hnotin
        rw [readBit_of_lt _ (by omega), hag, ← readBit_fin X1 ⟨outBuf + idx, _⟩]
        exact hX1_buf idx hidx
    have hblk2_cl : IsClassical N stage2_blk2 :=
      isClassical_copyBlocksCodes (by omega) hbase_le (by omega)
    have hsel_cl : IsClassical N stage2_sel :=
      isClassical_firstTrueSelectCodes
        (fun s hs => by have := hmul_w s hs; dsimp only [confQ]; omega)
        (fun s hs => by have := hmul_w s hs; dsimp only [ansQ]; omega)
        (by omega) (by omega) htake_N
    let Y2 := classicalRun stage2_blk2 Y
    have hblk2_res := readBit_classicalRun_copyBlocksCodes (N := N) (srcBase := outBuf)
      (dstBase := o₂) (stride := w₀) (blockLen := base) (count := S)
      (by omega) hbase_le (by omega) Y (fun s hs i hi => hY_ge (o₂ + s * w₀ + i) (by omega))
    have hY2_blk2 : ∀ s : Fin S,
        Y2 ∘ parBlock o₂ w₀ S N (by omega) s = inputState w₀ (inp s) := by
      intro s; funext i
      have hidx_lt : o₂ + s.1 * w₀ + i.1 < N := by have := hmul_w s.1 s.2; omega
      rw [Function.comp_apply, parBlock_apply,
        show parBlocksEmb o₂ w₀ S N (by omega) (s, i) = ⟨o₂ + s.1 * w₀ + i.1, hidx_lt⟩ from
          Fin.ext (by simp),
        ← readBit_fin Y2 ⟨o₂ + s.1 * w₀ + i.1, hidx_lt⟩]
      dsimp only [inputState]
      change readBit Y2 (o₂ + s.1 * w₀ + i.1) = (inp s).getD i.1 false
      by_cases hi : i.1 < base
      · rw [show Y2 = classicalRun stage2_blk2 Y from rfl, hblk2_res.1 s.1 s.2 i.1 hi,
          add_assoc, hY_buf (s.1 * base + i.1) (by
            have := Nat.mul_le_mul_right base (show s.1 + 1 ≤ S by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega)]
        exact hprep s i.1 hi
      · rw [show Y2 = classicalRun stage2_blk2 Y from rfl,
          hblk2_res.2 (o₂ + s.1 * w₀ + i.1) (fun s' hs' i' hi' => by
            rcases lt_trichotomy s.1 s' with hlt | rfl | hgt
            · have := Nat.mul_le_mul_right w₀ (show s.1 + 1 ≤ s' by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            · omega
            · have := Nat.mul_le_mul_right w₀ (show s' + 1 ≤ s.1 by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; omega),
          hY_ge (o₂ + s.1 * w₀ + i.1) (by omega),
          List.getD_eq_default (inp s) false ((hinp_len s).trans (Nat.le_of_not_lt hi))]
    have hpar2 := measureProb_parallel_copies_on (o := o₂) (w := w₀) (S := S) (N := N)
      hw₀_pos (by omega) (hw₀_eq ▸ wellFormed_simAnsCodes W K r) Y2 inp hY2_blk2 M (fun _ => ansBit)
      (fun s hs => hans_err s (mem_filter.mp hs).2)
    have hM_card_err : 1 - (S : ℝ) * err ≤ 1 - (M.card : ℝ) * err := by
      have hle_card : (M.card : ℝ) ≤ S :=
        by exact_mod_cast (Finset.card_le_univ M).trans_eq (Fintype.card_fin S)
      nlinarith
    rw [show stage2 = (stage2_blk2 ++ stage2_ans) ++ stage2_sel from rfl,
      Circuit.ofCodes_append, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
      Quantum.Circuit.eval_append, Circuit.eval_ofCodes_ket hblk2_cl,
      show classicalRun stage2_blk2 Y = Y2 from rfl,
      Circuit.measureProb_eval_ofCodes hsel_cl, ← sum_filter, ← measureProb]
    have hsub :
        (univ.filter fun Z : Fin N → Bool =>
          AgreeOff (parBlocksEmb o₂ w₀ S N (by omega)) Z Y2 ∧
          ∀ s ∈ M, Z (parBlock o₂ w₀ S N (by omega) s ⟨0, hw₀_pos⟩) = ansBit) ⊆
        (univ.filter fun Z : Fin N → Bool =>
          classicalRun stage2_sel Z ∈
            univ.filter fun Z' : Fin N → Bool => Z' ⟨res, by omega⟩ = ansBit) := by
      intro Z hZ
      obtain ⟨hZag, hZans⟩ := (mem_filter.mp hZ).2
      have hZ_conf : ∀ s : Fin S, readBit Z (confQ s.1) = goodConf s := fun s => by
        have hlt_c : confQ s.1 < N := by have := hmul_w s.1 s.2; dsimp only [confQ]; omega
        have hnotin : ∀ p : Fin S × Fin w₀,
            parBlocksEmb o₂ w₀ S N (by omega) p ≠ ⟨confQ s.1, hlt_c⟩ := by
          intro p heq; have hv := congrArg Fin.val heq
          rw [parBlocksEmb_apply_val] at hv
          dsimp only [confQ] at hv; have := hmul_w s.1 s.2; omega
        have hag1 := hZag ⟨confQ s.1, hlt_c⟩ hnotin
        have hag2 : Y2 ⟨confQ s.1, hlt_c⟩ = Y ⟨confQ s.1, hlt_c⟩ := by
          rw [← readBit_fin Y2, ← readBit_fin Y]
          exact hblk2_res.2 (confQ s.1) (fun s' _ _ _ => by
            have := hmul_w s.1 s.2; dsimp only [confQ]; omega)
        have hc := hY_conf s
        rw [parBlock_apply,
          show parBlocksEmb o₁ w₀ S N (by omega) (s, ⟨0, hw₀_pos⟩) = ⟨confQ s.1, hlt_c⟩ from
            Fin.ext (by simp [confQ])] at hc
        rw [readBit_of_lt _ hlt_c, hag1, hag2]
        exact hc
      have hZ_ge : ∀ q, o₂ + S * w₀ ≤ q → q < N → readBit Z q = false := fun q hq hqN => by
        have hnotin : ∀ p : Fin S × Fin w₀, parBlocksEmb o₂ w₀ S N (by omega) p ≠ ⟨q, hqN⟩ := by
          intro p heq; have hv := congrArg Fin.val heq
          rw [parBlocksEmb_apply_val] at hv; dsimp only at hv; have := hmul_w p.1.1 p.1.2; omega
        have hag1 := hZag ⟨q, hqN⟩ hnotin
        have hag2 := hblk2_res.2 q (fun s' hs' _ _ => by have := hmul_w s' hs'; omega)
        rw [readBit_of_lt _ hqN, hag1, ← readBit_fin Y2 ⟨q, hqN⟩, hag2]
        exact hY_ge q (by omega)
      have hZ_ans : ∀ s ∈ M, readBit Z (ansQ s.1) = ansBit := fun s hs => by
        have hlt_a : ansQ s.1 < N := by have := hmul_w s.1 s.2; dsimp only [ansQ]; omega
        have hza := hZans s hs
        rw [parBlock_apply,
          show parBlocksEmb o₂ w₀ S N (by omega) (s, ⟨0, hw₀_pos⟩) = ⟨ansQ s.1, hlt_a⟩ from
            Fin.ext (by simp [ansQ])] at hza
        rw [readBit_of_lt _ hlt_a]
        exact hza
      have hsel := readBit_classicalRun_firstTrueSelectCodes (N := N)
        (confQ := confQ) (ansQ := ansQ) (res := res) (found := found)
        (takeBase := takeBase) (S := S)
        (fun s hs => by have := hmul_w s hs; dsimp only [confQ]; omega)
        (fun s hs => by have := hmul_w s hs; dsimp only [ansQ]; omega)
        hres_found hfound_take htake_N Z
        (hZ_ge res (by omega) (by omega)) (hZ_ge found (by omega) (by omega))
        (fun s hs => hZ_ge (takeBase + s) (by omega) (by omega)) s₀.2
        (by rw [hZ_conf s₀]; exact hs₀)
        (fun s hs hcs => by
          let sf : Fin S := ⟨s, hs⟩
          have hsfM : sf ∈ M := mem_filter.mpr ⟨mem_univ _, by simpa [sf] using (hZ_conf sf) ▸ hcs⟩
          rw [hZ_ans sf hsfM, hZ_ans s₀ hs₀M])
      rw [hZ_ans s₀ hs₀M] at hsel
      rw [mem_filter]
      refine ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rw [← readBit_fin (classicalRun stage2_sel Z) ⟨res, by omega⟩]
      exact hsel
    exact le_trans (hM_card_err.trans hpar2.2) (measureProb_mono _ hsub)
  have herr_bnd : (S : ℝ) * err ≤ 1 / 8 := hr_err
  have hp1_le : 7 / 8 ≤ 1 - (S : ℝ) * err := by linarith
  have hp_prod : (2 / 3 : ℝ) ≤ (1 - (S : ℝ) * err) * (1 - (S : ℝ) * err) := by nlinarith
  have hcomp12 := measureProb_append_zeroAbove (k := o₂) (N := N)
    (c1 := stage1) (c2 := stage2) (X := X1) hsupp1 htgt2 S1 hS1_zero
    (fun Z : Fin N → Bool => Z ⟨res, by omega⟩ = ansBit)
    hpar1.2 hstage2_ans_prob (by linarith)
  exact hp_prod.trans hcomp12

private theorem mem_BQP_of_validP {L : Set (List Bool)} {t : ℕ → ℕ}
    (ht_comp : ComputableInPolyTime t encUnary encUnary) (N₀ : ℕ) (δ₀ : ℝ) (hδ0 : 0 < δ₀)
    (hδ1 : δ₀ ≤ 1 / 2) (validP : List (List Bool)) (r : ℕ)
    (hS_pos : 0 < validP.length)
    (hr_err : (validP.length : ℝ) * (1 - 2 * δ₀ ^ 2) ^ r ≤ 1 / 8)
    (hP_cons : ∀ s : Fin validP.length, QuantumLConsistent L t δ₀ (validP[s]))
    (hvalid_hit : ∀ x : List Bool, N₀ ≤ x.length →
      ∃ s : Fin validP.length, ∃ U : QuantumCircuitDesc,
        GeneratesCircuitWithinFor (validP[s]) x (t x.length) U (max 2 x.length) ∧
          1 / 2 + δ₀ < U.qubitProb x 0 true)
    (table : List (List Bool))
    (htable_iff : ∀ x : List Bool, x.length < N₀ → (x ∈ table ↔ x ∈ L)) :
    L ∈ BQP encBits := by
  classical
  let S : ℕ := validP.length
  let smallPred : ℕ × List Bool → Bool := fun p => decide (p.2 ∈ table)
  have hsmallPred : ComputableInPolyTime smallPred (encPair encUnary encBits) encBool :=
    computableInPolyTime_evalListMem table (.snd _ _)
  have hsmallBits : ComputableInPolyTime (fun p : ℕ × List Bool => [smallPred p])
      (encPair encUnary encBits) encBits :=
    (ComputableInPolyTime.ite hsmallPred (.const [true]) (.const [false])).of_enc_eq fun p => by
      cases smallPred p <;> rfl
  obtain ⟨smallCirc, hsmallCircCode, hsmallCircEval⟩ :=
    CircuitValue.exists_uniformCircuitFamily
      ComputableInPolyTime.id' (ComputableInPolyTime.const 1) hsmallBits
  let smallF : UniformCircuitFamily :=
    UniformCircuitFamily.ofBooleanCircuits (fun n => smallCirc n) hsmallCircCode
  let W : ℕ → ℕ := fun n => max 2 (n + t n)
  let K : ℕ → ℕ := t
  have hW_poly : ComputableInPolyTime W encUnary encUnary := by
    have hnt : ComputableInPolyTime (fun n => n + t n) encUnary encUnary :=
      ComputableInPolyTime.id'.unary_add' ht_comp
    have h2lt : ComputableInPolyTime (fun n => decide (2 < n + t n)) encUnary encBool :=
      ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 2).prod hnt)
    exact (ComputableInPolyTime.ite' h2lt hnt (.const 2)).of_enc_eq fun n => by
      by_cases h : 2 < n + t n
      · simp [W, h, max_eq_right h.le]
      · simp [W, h, max_eq_left (Nat.le_of_not_lt h)]
  have hK_poly : ComputableInPolyTime K encUnary encUnary := ht_comp
  let base : ℕ → ℕ := fun n => scBase (W n) (K n)
  have hbase_poly : ComputableInPolyTime base encUnary encUnary := by
    change ComputableInPolyTime (fun n => W n + K n * (3 * W n + 4)) encUnary encUnary
    exact hW_poly.unary_add' (hK_poly.unary_mul'
      (((ComputableInPolyTime.const 3).unary_mul' hW_poly).unary_add' (.const 4)))
  let w₀ : ℕ → ℕ := fun n => simQueryWidth (W n) (K n) r
  have hw₀_poly : ComputableInPolyTime w₀ encUnary encUnary :=
    computableInPolyTime_simQueryWidth hW_poly hK_poly (.const r)
  let prepFn : ℕ × List Bool → List Bool := fun p =>
    (validP.map fun P =>
      simQueryInp (W p.1) (K p.1)
        (parseSimCircuit P p.2 (t p.1) (max 2 p.1) (W p.1) (K p.1)).2 p.2).flatten
  have hprepFn : ComputableInPolyTime prepFn (encPair encUnary encBits) encBits :=
    computableInPolyTime_simQueryConcat hW_poly hK_poly ht_comp validP
  have hSbase_poly : ComputableInPolyTime (fun n => S * base n) encUnary encUnary :=
    (ComputableInPolyTime.const S).unary_mul' hbase_poly
  obtain ⟨prepCirc, hprepCircCode, hprepCircEval⟩ :=
    CircuitValue.exists_uniformCircuitFamily ComputableInPolyTime.id' hSbase_poly hprepFn
  let Z : ℕ → ℕ := fun n => n + (prepCirc n).code.1.length
  let outBuf : ℕ → ℕ := fun n => Z n + 1
  let o₁ : ℕ → ℕ := fun n => outBuf n + S * base n
  let o₂ : ℕ → ℕ := fun n => o₁ n + S * w₀ n
  let res : ℕ → ℕ := fun n => o₂ n + S * w₀ n
  let found : ℕ → ℕ := fun n => res n + 1
  let takeBase : ℕ → ℕ := fun n => found n + 1
  let widthMain : ℕ → ℕ := fun n => takeBase n + S
  let confQ (n s : ℕ) : ℕ := o₁ n + s * w₀ n
  let ansQ (n s : ℕ) : ℕ := o₂ n + s * w₀ n
  let stage0_rev (n : ℕ) : List GateCode :=
    Reversible.codes n (Z n) (prepCirc n).code.1
  let stage0_buf (n : ℕ) : List GateCode :=
    (List.range (S * base n)).map fun idx =>
      (false, outBuf n + idx, [Reversible.outQubit (Z n) ((prepCirc n).code.2.getD idx 0)])
  let stage0_blk1 (n : ℕ) : List GateCode :=
    copyBlocksCodes (outBuf n) (o₁ n) (w₀ n) (base n) S
  let stage1 (n : ℕ) : List GateCode :=
    parCopiesCodes (o₁ n) (w₀ n) S (simConfCodes (W n) (K n) r)
  let stage2_blk2 (n : ℕ) : List GateCode :=
    copyBlocksCodes (outBuf n) (o₂ n) (w₀ n) (base n) S
  let stage2_ans (n : ℕ) : List GateCode :=
    parCopiesCodes (o₂ n) (w₀ n) S (simAnsCodes (W n) (K n) r)
  let stage2_sel (n : ℕ) : List GateCode :=
    firstTrueSelectCodes (confQ n) (ansQ n) (res n) (found n) (takeBase n) S
  let gatesMain (n : ℕ) : List GateCode :=
    stage0_rev n ++ stage0_buf n ++ stage0_blk1 n ++ stage1 n ++
      (stage2_blk2 n ++ stage2_ans n ++ stage2_sel n) ++ swapCodes (res n)
  have hprepCode1 : ComputableInPolyTime (fun n => (prepCirc n).code.1)
      encUnary (encList encGate) := hprepCircCode.fst'
  have hprepCode2 : ComputableInPolyTime (fun n => (prepCirc n).code.2)
      encUnary (encList encNat) := hprepCircCode.snd'
  have hZ : ComputableInPolyTime Z encUnary encUnary :=
    ComputableInPolyTime.id'.unary_add' ((ComputableInPolyTime.length_list encGate).comp hprepCode1)
  have houtBuf : ComputableInPolyTime outBuf encUnary encUnary := hZ.unary_add' (.const 1)
  have ho₁ : ComputableInPolyTime o₁ encUnary encUnary := houtBuf.unary_add' hSbase_poly
  have ho₂ : ComputableInPolyTime o₂ encUnary encUnary :=
    ho₁.unary_add' ((ComputableInPolyTime.const S).unary_mul' hw₀_poly)
  have hres : ComputableInPolyTime res encUnary encUnary :=
    ho₂.unary_add' ((ComputableInPolyTime.const S).unary_mul' hw₀_poly)
  have hfound : ComputableInPolyTime found encUnary encUnary := hres.unary_add' (.const 1)
  have htakeBase : ComputableInPolyTime takeBase encUnary encUnary := hfound.unary_add' (.const 1)
  have hwidthMain : ComputableInPolyTime widthMain encUnary encUnary :=
    htakeBase.unary_add' (.const S)
  have hstage0_rev_poly : ComputableInPolyTime stage0_rev encUnary (encList encGateCode) :=
    Reversible.computableInPolyTime_codes ComputableInPolyTime.id' hZ hprepCode1
  have hstage0_buf_poly : ComputableInPolyTime stage0_buf encUnary (encList encGateCode) := by
    have hrng := ComputableInPolyTime.range.comp hSbase_poly
    refine ComputableInPolyTime.mapWithInput hrng ?_
    have hn := ComputableInPolyTime.fst encUnary encUnary
    have hidx := ComputableInPolyTime.snd encUnary encUnary
    have ht : ComputableInPolyTime (fun p : ℕ × ℕ => outBuf p.1 + p.2)
        (encPair encUnary encUnary) encUnary := (houtBuf.comp hn).unary_add' hidx
    have hwire0 : ComputableInPolyTime (fun p : ℕ × ℕ => (prepCirc p.1).code.2.getD p.2 0)
        (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput (hprepCode2.comp hn) hidx 0
    have houtQ : ComputableInPolyTime (fun p : ℕ × ℕ =>
        Reversible.outQubit (Z p.1) ((prepCirc p.1).code.2.getD p.2 0))
        (encPair encUnary encUnary) encUnary :=
      (ComputableInPolyTime.binary_min_unary' (hZ.comp hn) hwire0).of_enc_eq fun _ => rfl
    have hcs :=
      (ComputableInPolyTime.cons encUnary).comp (houtQ.prod (ComputableInPolyTime.const []))
    exact ((ComputableInPolyTime.const false).prod (ht.prod hcs)).of_enc_eq fun _ => rfl
  have hstage0_blk1_poly : ComputableInPolyTime stage0_blk1 encUnary (encList encGateCode) :=
    computableInPolyTime_copyBlocksCodes houtBuf ho₁ hw₀_poly hbase_poly (.const S)
  have hstage1_poly : ComputableInPolyTime stage1 encUnary (encList encGateCode) :=
    computableInPolyTime_parCopiesCodes ho₁ hw₀_poly (.const S)
      (computableInPolyTime_simConfCodes hW_poly hK_poly (.const r))
  have hstage2_blk2_poly : ComputableInPolyTime stage2_blk2 encUnary (encList encGateCode) :=
    computableInPolyTime_copyBlocksCodes houtBuf ho₂ hw₀_poly hbase_poly (.const S)
  have hstage2_ans_poly : ComputableInPolyTime stage2_ans encUnary (encList encGateCode) :=
    computableInPolyTime_parCopiesCodes ho₂ hw₀_poly (.const S)
      (computableInPolyTime_simAnsCodes hW_poly hK_poly (.const r))
  have hstage2_sel_poly : ComputableInPolyTime stage2_sel encUnary (encList encGateCode) := by
    have hrng := ComputableInPolyTime.range.comp (ComputableInPolyTime.const (encIn := encUnary) S)
    have hflat := ComputableInPolyTime.flatMapWithInput
        (f := fun n s =>
          firstTrueStepCodes (confQ n) (ansQ n) (res n) (found n) (takeBase n) s) hrng (by
      have hn := ComputableInPolyTime.fst encUnary encUnary
      have hs := ComputableInPolyTime.snd encUnary encUnary
      have hf' := hfound.comp hn
      have hr' := hres.comp hn
      have htb' := htakeBase.comp hn
      have hconf' : ComputableInPolyTime (fun p : ℕ × ℕ => confQ p.1 p.2)
          (encPair encUnary encUnary) encUnary :=
        (ho₁.comp hn).unary_add' (hs.unary_mul' (hw₀_poly.comp hn))
      have hans' : ComputableInPolyTime (fun p : ℕ × ℕ => ansQ p.1 p.2)
          (encPair encUnary encUnary) encUnary :=
        (ho₂.comp hn).unary_add' (hs.unary_mul' (hw₀_poly.comp hn))
      have htks : ComputableInPolyTime (fun p : ℕ × ℕ => takeBase p.1 + p.2)
          (encPair encUnary encUnary) encUnary := htb'.unary_add' hs
      have g0 : ComputableInPolyTime (fun p : ℕ × ℕ => ((false, found p.1, []) : GateCode))
          (encPair encUnary encUnary) encGateCode :=
        (ComputableInPolyTime.const false).prod (hf'.prod (ComputableInPolyTime.const []))
      have g1 : ComputableInPolyTime (fun p : ℕ × ℕ =>
          ((false, takeBase p.1 + p.2, [confQ p.1 p.2, found p.1]) : GateCode))
          (encPair encUnary encUnary) encGateCode :=
        (ComputableInPolyTime.const false).prod (htks.prod
          ((ComputableInPolyTime.cons encUnary).comp (hconf'.prod
            ((ComputableInPolyTime.cons encUnary).comp
              (hf'.prod (ComputableInPolyTime.const []))))))
      have g3 : ComputableInPolyTime (fun p : ℕ × ℕ =>
          ((false, res p.1, [takeBase p.1 + p.2, ansQ p.1 p.2]) : GateCode))
          (encPair encUnary encUnary) encGateCode :=
        (ComputableInPolyTime.const false).prod (hr'.prod
          ((ComputableInPolyTime.cons encUnary).comp (htks.prod
            ((ComputableInPolyTime.cons encUnary).comp
              (hans'.prod (ComputableInPolyTime.const []))))))
      have g4 : ComputableInPolyTime (fun p : ℕ × ℕ =>
          ((false, found p.1, [takeBase p.1 + p.2]) : GateCode))
          (encPair encUnary encUnary) encGateCode :=
        (ComputableInPolyTime.const false).prod (hf'.prod
          ((ComputableInPolyTime.cons encUnary).comp (htks.prod (ComputableInPolyTime.const []))))
      have c4 := (ComputableInPolyTime.cons encGateCode).comp
        (g4.prod (ComputableInPolyTime.const []))
      have c3 := (ComputableInPolyTime.cons encGateCode).comp (g3.prod c4)
      have c2 := (ComputableInPolyTime.cons encGateCode).comp (g0.prod c3)
      have c1 := (ComputableInPolyTime.cons encGateCode).comp (g1.prod c2)
      have c0 : ComputableInPolyTime (fun p : ℕ × ℕ =>
          firstTrueStepCodes (confQ p.1) (ansQ p.1) (res p.1) (found p.1) (takeBase p.1) p.2)
          (encPair encUnary encUnary) (encList encGateCode) :=
        ((ComputableInPolyTime.cons encGateCode).comp (g0.prod c1)).of_enc_eq fun _ => rfl
      exact c0)
    exact hflat.of_enc_eq fun _ => rfl
  have hstage3_poly : ComputableInPolyTime (fun n => swapCodes (res n))
      encUnary (encList encGateCode) := computableInPolyTime_swapCodes hres
  have hgatesMain_poly : ComputableInPolyTime gatesMain encUnary (encList encGateCode) :=
    ((hstage0_rev_poly.listAppend' hstage0_buf_poly).listAppend' hstage0_blk1_poly).listAppend'
      hstage1_poly |>.listAppend'
        (((hstage2_blk2_poly.listAppend' hstage2_ans_poly).listAppend' hstage2_sel_poly).listAppend'
          hstage3_poly) |>.of_enc_eq fun _ => by simp only [gatesMain, List.append_assoc]
  have hltN₀ : ComputableInPolyTime (fun n => decide (n < N₀)) encUnary encBool :=
    ComputableInPolyTime.unary_lt.comp (ComputableInPolyTime.id'.prod (.const N₀))
  have hbase_le_w₀ : ∀ n, base n ≤ w₀ n := fun n => by
    have h0 := scBase_le_simWidth (W n) (K n)
    have h1 : simWidth (W n) (K n) ≤ w₀ n := by
      simp only [w₀, simQueryWidth_eq, Amplify.width, Amplify.base]
      have hmul : simWidth (W n) (K n) ≤ (2 * r + 1) * simWidth (W n) (K n) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact h0.trans h1
  have hbase_pos : ∀ n, 0 < base n := fun n => by
    have := simWidth_pos (W n) (K n)
    simp only [base, scBase_eq, W]
    omega
  have hw₀_pos : ∀ n, 0 < w₀ n := fun n => lt_of_lt_of_le (hbase_pos n) (hbase_le_w₀ n)
  have hgatesMain_wf : ∀ n, ∀ g ∈ gatesMain n, g.WellFormed (widthMain n) := by
    intro n g hg
    have h1 : IsClassical (widthMain n) (stage0_rev n) :=
      Reversible.isClassical_codes le_rfl (by
        dsimp [widthMain, takeBase, found, res, o₂, o₁, outBuf, Z]
        omega)
    have h2 : IsClassical (widthMain n) (stage0_buf n) := by
      intro g' hg'
      simp only [stage0_buf, List.mem_map, List.mem_range] at hg'
      obtain ⟨idx, hidx, rfl⟩ := hg'
      have hoq : Reversible.outQubit (Z n) ((prepCirc n).code.2.getD idx 0) ≤ Z n :=
        Nat.min_le_left _ _
      refine ⟨rfl, by simp, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨by simp only [List.mem_singleton]; dsimp only [outBuf]; omega,
          List.nodup_singleton _⟩
      · intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;>
          (dsimp only [widthMain, takeBase, found, res, o₂, o₁, outBuf, Z] at *; omega)
    have h3 : IsClassical (widthMain n) (stage0_blk1 n) :=
      isClassical_copyBlocksCodes (le_refl _) (hbase_le_w₀ n)
        (by dsimp [widthMain, takeBase, found, res, o₂]; omega)
    have h4 : ∀ g' ∈ stage1 n, g'.WellFormed (widthMain n) :=
      wellFormed_parCopiesCodes (o := o₁ n) (w := w₀ n) (S := S) (N := widthMain n)
        (by dsimp [widthMain, takeBase, found, res, o₂]; omega)
        (wellFormed_simConfCodes (W n) (K n) r)
    have h5 : IsClassical (widthMain n) (stage2_blk2 n) :=
      isClassical_copyBlocksCodes (by dsimp [o₂, o₁]; omega) (hbase_le_w₀ n)
        (by dsimp [widthMain, takeBase, found, res]; omega)
    have h6 : ∀ g' ∈ stage2_ans n, g'.WellFormed (widthMain n) :=
      wellFormed_parCopiesCodes (o := o₂ n) (w := w₀ n) (S := S) (N := widthMain n)
        (by dsimp [widthMain, takeBase, found, res]; omega)
        (wellFormed_simAnsCodes (W n) (K n) r)
    have h7 : IsClassical (widthMain n) (stage2_sel n) := by
      refine isClassical_firstTrueSelectCodes ?_ ?_
        (by dsimp [found]; omega) (by dsimp [takeBase]; omega) le_rfl
      · intro s hs
        have := Nat.mul_le_mul_right (w₀ n) (show s + 1 ≤ S by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        have hpos := hw₀_pos n
        dsimp only [confQ, res, o₂]; omega
      · intro s hs
        have := Nat.mul_le_mul_right (w₀ n) (show s + 1 ≤ S by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        have hpos := hw₀_pos n
        dsimp only [ansQ, res]; omega
    have h8 : IsClassical (widthMain n) (swapCodes (res n)) :=
      isClassical_swapCodes (by dsimp [res, o₂, o₁, outBuf, Z]; omega)
        (by dsimp [widthMain, takeBase, found]; omega)
    simp only [gatesMain, List.mem_append] at hg
    rcases hg with (((((hg | hg) | hg) | hg) | (hg | hg) | hg) | hg)
    · exact (h1 g hg).2
    · exact (h2 g hg).2
    · exact (h3 g hg).2
    · exact h4 g hg
    · exact (h5 g hg).2
    · exact h6 g hg
    · exact (h7 g hg).2
    · exact (h8 g hg).2
  let F : UniformCircuitFamily :=
    { width := fun n => if decide (n < N₀) = true then smallF.width n else widthMain n
      gates := fun n => if decide (n < N₀) = true then smallF.gates n else gatesMain n
      computableInPolyTime_width :=
        ComputableInPolyTime.ite' hltN₀ smallF.computableInPolyTime_width hwidthMain
      computableInPolyTime_gates :=
        ComputableInPolyTime.ite' hltN₀ smallF.computableInPolyTime_gates hgatesMain_poly
      le_width := fun n => by
        by_cases h : n < N₀
        · simp [h, smallF.le_width n]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          dsimp only [widthMain, takeBase, found, res, o₂, o₁, outBuf, Z]
          omega
      width_pos := fun n => by
        by_cases h : n < N₀
        · simp [h, smallF.width_pos n]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          dsimp only [widthMain, takeBase, found, res, o₂, o₁, outBuf, Z]
          omega
      wellFormed := fun n g hg => by
        by_cases h : n < N₀
        · simp only [h, decide_true, ↓reduceIte] at hg ⊢
          exact smallF.wellFormed n g hg
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte] at hg ⊢
          exact hgatesMain_wf n g hg }
  refine ⟨F, fun x => ?_⟩
  simp only [encBits_apply]
  by_cases hxN₀ : x.length < N₀
  · have hprob : F.acceptProb x = if x ∈ table then 1 else 0 := by
      have hsmall : F.acceptProb x = smallF.acceptProb x := by
        simp [UniformCircuitFamily.acceptProb, F, hxN₀]
      rw [hsmall, UniformCircuitFamily.acceptProb_ofBooleanCircuits _ hsmallCircCode]
      have heval := hsmallCircEval x.length (fun i => x[i]) 0
      have hlist : List.ofFn (fun i : Fin x.length => x[i]) = x := List.ofFn_getElem
      rw [hlist] at heval
      by_cases hx' : x ∈ table <;> simp [smallPred, hx'] at heval <;> simp [heval, hx']
    rw [hprob]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · simp [(htable_iff x hxN₀).mpr hx]; norm_num
    · have hnt : x ∉ table := fun h => hx ((htable_iff x hxN₀).mp h)
      simp [hnt]
  · have hNx : N₀ ≤ x.length := Nat.le_of_not_lt hxN₀
    set n := x.length
    set N := widthMain n
    have hF_acc : F.acceptProb x = acceptProb N (gatesMain n) x := by
      rw [UniformCircuitFamily.acceptProb]
      change acceptProb (if decide (n < N₀) = true then smallF.width n else widthMain n)
        (if decide (n < N₀) = true then smallF.gates n else gatesMain n) x =
          acceptProb N (gatesMain n) x
      have hdec : decide (n < N₀) = false := decide_eq_false hxN₀
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [hF_acc]
    let stage0 := stage0_rev n ++ stage0_buf n ++ stage0_blk1 n
    let stage2 := stage2_blk2 n ++ stage2_ans n ++ stage2_sel n
    have hgates_eq : gatesMain n = (stage0 ++ (stage1 n ++ stage2)) ++ swapCodes (res n) := by
      simp only [gatesMain, stage0, stage1, stage2, List.append_assoc]
    have hstage0_cl : IsClassical N stage0 := by
      refine IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Reversible.isClassical_codes le_rfl
          (by dsimp [N, widthMain, takeBase, found, res, o₂, o₁, outBuf, Z]; omega)
      · intro g' hg'
        simp only [stage0_buf, List.mem_map, List.mem_range] at hg'
        obtain ⟨idx, hidx, rfl⟩ := hg'
        have hoq : Reversible.outQubit (Z n) ((prepCirc n).code.2.getD idx 0) ≤ Z n :=
          Nat.min_le_left _ _
        refine ⟨rfl, by simp, ?_, ?_⟩
        · exact List.nodup_cons.mpr ⟨by simp only [List.mem_singleton]; dsimp only [outBuf]; omega,
            List.nodup_singleton _⟩
        · intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;>
            (dsimp only [N, widthMain, takeBase, found, res, o₂, o₁, outBuf, Z] at *; omega)
      · exact isClassical_copyBlocksCodes (le_refl _) (hbase_le_w₀ n)
          (by dsimp [N, widthMain, takeBase, found, res, o₂]; omega)
    let X0 : Fin N → Bool := inputState N x
    let Xrev := classicalRun (stage0_rev n) X0
    let Xbuf := classicalRun (stage0_buf n) Xrev
    set X1 := classicalRun stage0 X0
    have hX1_eq : X1 = classicalRun (stage0_blk1 n) Xbuf := by
      simp only [X1, stage0, classicalRun_append, Xrev, Xbuf]
    have hprep_out : ∀ idx < S * base n,
        readBit Xrev (Reversible.outQubit (Z n) ((prepCirc n).code.2.getD idx 0)) =
          (prepFn (n, x)).getD idx false := by
      intro idx hidx
      have hcodes := Reversible.readBit_classicalRun_codes (W := N) (n := n) (z := Z n)
        (gates := (prepCirc n).code.1) le_rfl
        (by dsimp [N, widthMain, takeBase, found, res, o₂, o₁, outBuf, Z]; omega)
        (xs := x) rfl (fun p => readBit_inputState
          (by dsimp [N, widthMain, takeBase, found, res, o₂, o₁, outBuf, Z]; omega) p)
        (Reversible.outQubit (Z n) ((prepCirc n).code.2.getD idx 0))
      change readBit Xrev _ = _
      rw [hcodes]
      let j : Fin (S * base n) := ⟨idx, hidx⟩
      have heval := hprepCircEval n (fun i => x[i]) j
      have hout : (prepCirc n).code.2.getD idx 0 = ((prepCirc n).outputs j).toNat := by
        simp [Circuits.Circuit.code, List.getD_eq_getElem?_getD, j, hidx]
      have houtz : ((prepCirc n).outputs j).toNat ≤ Z n := by
        dsimp only [Z]
        rw [Circuits.Circuit.length_code_fst]
        exact ((prepCirc n).outputs j).toNat_lt.le
      have hlist : List.ofFn (fun i : Fin n => x[i]) = x := List.ofFn_getElem
      rw [hout]
      unfold Reversible.outQubit
      rw [min_eq_right houtz]
      rw [Circuits.Circuit.eval_eq_getD _ _ false, hlist] at heval
      exact heval
    have hXrev_ge : ∀ q, Z n ≤ q → readBit Xrev q = false := by
      intro q hq
      have hcodes := Reversible.readBit_classicalRun_codes (W := N) (n := n) (z := Z n)
        (gates := (prepCirc n).code.1) le_rfl
        (by dsimp [N, widthMain, takeBase, found, res, o₂, o₁, outBuf, Z]; omega)
        (xs := x) rfl (fun p => readBit_inputState
          (by dsimp [N, widthMain, takeBase, found, res, o₂, o₁, outBuf, Z]; omega) p) q
      change readBit Xrev q = false
      rw [hcodes, List.getD_eq_default _ _ (by simp; dsimp only [Z] at hq; omega)]
    have hbuf_nodup : ((stage0_buf n).map GateCode.target).Nodup := by
      rw [show stage0_buf n = _ from rfl, List.map_map]
      refine List.nodup_range.map fun i j h => ?_
      simp only [Function.comp_apply, GateCode.target] at h
      omega
    have hbuf_noread : ∀ g ∈ stage0_buf n, ∀ g' ∈ stage0_buf n, g.target ∉ g'.controls := by
      intro g hg g' hg'
      simp only [stage0_buf, List.mem_map, List.mem_range] at hg hg'
      obtain ⟨i, _, rfl⟩ := hg
      obtain ⟨j, _, rfl⟩ := hg'
      have hoq : Reversible.outQubit (Z n) ((prepCirc n).code.2.getD j 0) ≤ Z n :=
        Nat.min_le_left _ _
      simp only [GateCode.target, GateCode.controls, List.mem_singleton]
      dsimp only [outBuf]
      omega
    have hbuf_lt : ∀ g ∈ stage0_buf n, g.target < N := by
      intro g hg
      simp only [stage0_buf, List.mem_map, List.mem_range] at hg
      obtain ⟨i, hi, rfl⟩ := hg
      dsimp only [GateCode.target, N, widthMain, takeBase, found, res, o₂, o₁, outBuf, Z] at *
      omega
    have hXbuf_val : ∀ idx < S * base n,
        readBit Xbuf (outBuf n + idx) = (prepFn (n, x)).getD idx false := by
      intro idx hidx
      have hg_mem : ((false, outBuf n + idx,
          [Reversible.outQubit (Z n) ((prepCirc n).code.2.getD idx 0)]) : GateCode) ∈
          stage0_buf n :=
        List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩
      have hmem := readBit_classicalRun_of_mem hbuf_lt hbuf_nodup hbuf_noread Xrev hg_mem
      have hz := hXrev_ge (outBuf n + idx) (by dsimp [outBuf]; omega)
      rw [show Xbuf = classicalRun (stage0_buf n) Xrev from rfl, hmem, GateCode.target,
        GateCode.controls, hz, Bool.false_xor]
      simp only [List.all_cons, List.all_nil, Bool.and_true, hprep_out idx hidx]
    have hXbuf_ge : ∀ q, o₁ n ≤ q → readBit Xbuf q = false := by
      intro q hq
      rw [show Xbuf = classicalRun (stage0_buf n) Xrev from rfl,
        readBit_classicalRun_of_forall_ne (fun g hg => by
          simp only [stage0_buf, List.mem_map, List.mem_range] at hg
          obtain ⟨i, hi, rfl⟩ := hg
          simp only [GateCode.target]
          dsimp only [o₁] at hq; omega), hXrev_ge q (by dsimp [o₁, outBuf] at hq; omega)]
    have hblk1_res := readBit_classicalRun_copyBlocksCodes (N := N) (srcBase := outBuf n)
      (dstBase := o₁ n) (stride := w₀ n) (blockLen := base n) (count := S)
      (le_refl _) (hbase_le_w₀ n) (by dsimp [N, widthMain, takeBase, found, res, o₂]; omega) Xbuf
      (fun s hs i hi => hXbuf_ge (o₁ n + s * w₀ n + i) (by omega))
    have hX1_buf : ∀ idx < S * base n,
        readBit X1 (outBuf n + idx) = (prepFn (n, x)).getD idx false := by
      intro idx hidx
      rw [hX1_eq, hblk1_res.2 (outBuf n + idx) (fun s hs i hi => by
        dsimp only [o₁]; omega), hXbuf_val idx hidx]
    have hX1_ge : ∀ q, o₂ n ≤ q → readBit X1 q = false := by
      intro q hq
      rw [hX1_eq, hblk1_res.2 q (fun s hs i hi => by
        have hmul := Nat.mul_le_mul_right (w₀ n) (show s + 1 ≤ S by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hbw := hbase_le_w₀ n
        dsimp only [o₂] at hq; omega), hXbuf_ge q (by dsimp [o₂] at hq; omega)]
    let inp : Fin S → List Bool := fun s =>
      simQueryInp (W n) (K n)
        (parseSimCircuit (validP[s]) x (t n) (max 2 n) (W n) (K n)).2 x
    have hX1_blk1 : ∀ s : Fin S,
        X1 ∘ parBlock (o₁ n) (w₀ n) S N
          (by dsimp only [N, widthMain, takeBase, found, res, o₂]; omega) s =
          inputState (w₀ n) (inp s) := by
      intro s
      funext i
      have hidx_lt : o₁ n + s.1 * w₀ n + i.1 < N := by
        have := Nat.mul_le_mul_right (w₀ n) (show s.1 + 1 ≤ S by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        dsimp only [N, widthMain, takeBase, found, res, o₂]; omega
      rw [Function.comp_apply, parBlock_apply,
        show parBlocksEmb (o₁ n) (w₀ n) S N
            (by dsimp only [N, widthMain, takeBase, found, res, o₂]; omega) (s, i) =
            ⟨o₁ n + s.1 * w₀ n + i.1, hidx_lt⟩ from Fin.ext (by simp),
        ← readBit_fin X1 ⟨o₁ n + s.1 * w₀ n + i.1, hidx_lt⟩]
      dsimp only [inputState]
      change readBit X1 (o₁ n + s.1 * w₀ n + i.1) = (inp s).getD i.1 false
      by_cases hi : i.1 < base n
      · rw [hX1_eq, hblk1_res.1 s.1 s.2 i.1 hi, add_assoc, hXbuf_val (s.1 * base n + i.1) (by
          have := Nat.mul_le_mul_right (base n) (show s.1 + 1 ≤ S by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega)]
        exact getD_simQueryConcat_eq s.2 hi
      · rw [hX1_eq, hblk1_res.2 (o₁ n + s.1 * w₀ n + i.1) (fun s' hs' i' hi' => by
          rcases lt_trichotomy s.1 s' with hlt | rfl | hgt
          · have := Nat.mul_le_mul_right (w₀ n) (show s.1 + 1 ≤ s' by omega)
            rw [Nat.add_mul, Nat.one_mul] at this
            omega
          · omega
          · have := Nat.mul_le_mul_right (w₀ n) (show s' + 1 ≤ s.1 by omega)
            rw [Nat.add_mul, Nat.one_mul] at this
            have hbw := hbase_le_w₀ n
            omega),
          hXbuf_ge (o₁ n + s.1 * w₀ n + i.1) (by omega),
          List.getD_eq_default (inp s) false (by
            simpa [inp, base, length_simQueryInp] using Nat.le_of_not_lt hi)]
    let Us : Fin S → QuantumCircuitDesc := fun s =>
      parseSimCircuit (validP[s]) x (t n) (max 2 n) (W n) (K n)
    have hUs_wf : ∀ s : Fin S, (Us s).WellFormed (min (max 2 n) (W n)) ∧
        (Us s).1 ≤ W n ∧ (Us s).2.length ≤ K n := fun s => by
      have h := parseSimCircuit_wellFormed (validP[s]) x (t n) (max 2 n) (W n) (K n)
      have hWmax : max 2 (W n) = W n := max_eq_right (le_max_left 2 _)
      rw [hWmax] at h
      exact h
    have hUs_max2 : ∀ s : Fin S, (Us s).WellFormed (max 2 n) := fun s => by
      have h := (hUs_wf s).1
      have hle : max 2 n ≤ W n :=
        max_le (le_max_left 2 _) (le_trans (Nat.le_add_right n _) (le_max_right 2 _))
      rwa [min_eq_left hle] at h
    let goodConf : Fin S → Bool := fun s => decide (1 / 2 + δ₀ < (Us s).qubitProb x 0 true)
    let err : ℝ := (1 - 2 * δ₀ ^ 2) ^ r
    have hconf_err : ∀ s : Fin S,
        (if goodConf s then acceptProb (w₀ n) (simConfCodes (W n) (K n) r) (inp s)
         else 1 - acceptProb (w₀ n) (simConfCodes (W n) (K n) r) (inp s)) ≥ 1 - err := by
      intro s
      have hWf := hUs_wf s
      by_cases hgt : 1 / 2 + δ₀ < (Us s).qubitProb x 0 true
      · simp only [goodConf, decide_eq_true hgt, ↓reduceIte]
        exact one_sub_le_acceptProb_simConfCodes (hUs_max2 s) hWf.2.1 hWf.2.2
          (le_trans (le_max_right 2 n) (hUs_max2 s).2.1) hδ0 hδ1 hgt.le
      · simp only [goodConf, decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨U', ⟨out, hout, hdec, hwfU'⟩, h1, _⟩ := hP_cons s x
        have hUW' : U'.1 ≤ W n := (le_length_of_decodeQuantumCircuit? hdec).1.trans
          ((length_mem_condUniversalTMRunFor_le hout).trans
            (le_trans (Nat.le_add_left _ n) (le_max_right 2 _)))
        have hUK' : U'.2.length ≤ K n := (le_length_of_decodeQuantumCircuit? hdec).2.trans
          (length_mem_condUniversalTMRunFor_le hout)
        have hUeq : Us s = U' :=
          parseSimCircuit_eq_of_generates ⟨out, hout, hdec, hwfU'⟩ hUW' hUK'
        rw [hUeq] at hgt
        rcases h1 with htrue | hfalse
        · exact absurd htrue hgt
        · have hbound := acceptProb_simConfCodes_le (r := r) hwfU' hUW' hUK'
            (le_trans (le_max_right 2 _) hwfU'.2.1) hδ0 hδ1 hfalse.le
          have hEq2 : inp s = simQueryInp (W n) (K n) U'.2 x := by
            change simQueryInp (W n) (K n) (Us s).2 x = _
            rw [hUeq]
          rw [hEq2]
          dsimp only [w₀, err]
          linarith
    have hM_ne : ∃ s₀ : Fin S, goodConf s₀ = true := by
      obtain ⟨s₀, U', ⟨out, hout, hdec, hwfU'⟩, hU'true⟩ := hvalid_hit x hNx
      have hUeq : Us s₀ = U' := parseSimCircuit_eq_of_generates ⟨out, hout, hdec, hwfU'⟩
        ((le_length_of_decodeQuantumCircuit? hdec).1.trans
          ((length_mem_condUniversalTMRunFor_le hout).trans
            (le_trans (Nat.le_add_left _ n) (le_max_right 2 _))))
        ((le_length_of_decodeQuantumCircuit? hdec).2.trans
          (length_mem_condUniversalTMRunFor_le hout))
      exact ⟨s₀, decide_eq_true (by rwa [hUeq])⟩
    have hans_err : ∀ s : Fin S, goodConf s = true →
        (if charBit L x then acceptProb (w₀ n) (simAnsCodes (W n) (K n) r) (inp s)
         else 1 - acceptProb (w₀ n) (simAnsCodes (W n) (K n) r) (inp s)) ≥ 1 - err := by
      intro s hs
      have hgt : 1 / 2 + δ₀ < (Us s).qubitProb x 0 true := of_decide_eq_true hs
      obtain ⟨U', ⟨out, hout, hdec, hwfU'⟩, _, h2⟩ := hP_cons s x
      have hUeq : Us s = U' := parseSimCircuit_eq_of_generates ⟨out, hout, hdec, hwfU'⟩
        ((le_length_of_decodeQuantumCircuit? hdec).1.trans
          ((length_mem_condUniversalTMRunFor_le hout).trans
            (le_trans (Nat.le_add_left _ n) (le_max_right 2 _))))
        ((le_length_of_decodeQuantumCircuit? hdec).2.trans
          (length_mem_condUniversalTMRunFor_le hout))
      have hprob : 1 / 2 + δ₀ < (Us s).qubitProb x 1 (charBit L x) := by
        rw [hUeq] at hgt ⊢; exact h2 hgt
      have hWf := hUs_wf s
      have hU2 : 2 ≤ (Us s).1 := (le_max_left 2 n).trans (hUs_max2 s).2.1
      cases hcb : charBit L x
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hcb] at hprob
        have hbound := acceptProb_simAnsCodes_le (r := r) (hUs_max2 s) hWf.2.1 hWf.2.2 hU2
          (le_trans (le_max_right 2 n) (hUs_max2 s).2.1) hδ0 hδ1 hprob.le
        linarith
      · simp only [↓reduceIte]; rw [hcb] at hprob
        exact one_sub_le_acceptProb_simAnsCodes (hUs_max2 s) hWf.2.1 hWf.2.2 hU2
          (le_trans (le_max_right 2 n) (hUs_max2 s).2.1) hδ0 hδ1 hprob.le
    have hprob_char : (2 / 3 : ℝ) ≤
        measureProb (Circuit.eval (Circuit.ofCodes N (stage1 n ++ stage2)) (ket X1))
          (univ.filter fun Z : Fin N → Bool =>
            Z ⟨res n, by dsimp [N, widthMain, takeBase, found]; omega⟩ = charBit L x) :=
      stage12_acceptProb (outBuf := outBuf n) (o₁ := o₁ n) (o₂ := o₂ n) (res := res n)
        (found := found n) (takeBase := takeBase n) (N := N)
        rfl (hbase_le_w₀ n) (hw₀_pos n) (le_refl _) (le_refl _) (le_refl _)
        (by dsimp [found]; omega) (by dsimp [takeBase]; omega) le_rfl
        X1 (prepFn (n, x)) inp (charBit L x)
        (fun s i hi => getD_simQueryConcat_eq s.2 hi)
        (fun s => by simp [inp, base, length_simQueryInp])
        hX1_buf hX1_ge hX1_blk1 goodConf err (pow_nonneg (by nlinarith) r)
        hconf_err hM_ne hans_err hr_err
    have hswap_cl : IsClassical N (swapCodes (res n)) :=
      isClassical_swapCodes (by dsimp [res, o₂, o₁, outBuf, Z]; omega)
        (by dsimp [N, widthMain, takeBase, found]; omega)
    have hacc_eq : acceptProb N (gatesMain n) x =
        measureProb (Circuit.eval (Circuit.ofCodes N (stage1 n ++ stage2)) (ket X1))
          (univ.filter fun Z : Fin N → Bool =>
            Z ⟨res n, by dsimp [N, widthMain, takeBase, found]; omega⟩ = true) := by
      rw [Cslib.Quantum.acceptProb, Circuit.run, hgates_eq, Circuit.ofCodes_append,
        Quantum.Circuit.eval_append, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
        Circuit.eval_ofCodes_ket hstage0_cl, Circuit.measureProb_eval_ofCodes hswap_cl,
        ← sum_filter, ← measureProb]
      congr 1
      ext Z'
      simp only [mem_filter, mem_univ, true_and]
      rw [mem_accepting (by dsimp [N, widthMain, takeBase, found, res, o₂, o₁, outBuf, Z]; omega),
        ← readBit_fin (classicalRun (swapCodes (res n)) Z')
        ⟨0, by dsimp [N, widthMain, takeBase, found, res, o₂, o₁, outBuf, Z]; omega⟩]
      change readBit (classicalRun (swapCodes (res n)) Z') 0 = true ↔ _
      rw [readBit_classicalRun_swapCodes (by dsimp [res, o₂, o₁, outBuf, Z]; omega)
        (by dsimp [N, widthMain, takeBase, found]; omega),
        readBit_of_lt _ (by dsimp [N, widthMain, takeBase, found]; omega)]
    rw [hacc_eq]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have hcb : charBit L x = true := charBit_of_mem hx
      rwa [hcb] at hprob_char
    · have hcb : charBit L x = false := charBit_of_not_mem hx
      rw [hcb] at hprob_char
      set q₀ : Fin N := ⟨res n, by dsimp [N, widthMain, takeBase, found]; omega⟩
      have hdisj : Disjoint (univ.filter fun Z : Fin N → Bool => Z q₀ = true)
          (univ.filter fun Z : Fin N → Bool => Z q₀ = false) :=
        Finset.disjoint_filter.mpr fun Z _ h1 h2 => by simp [h1] at h2
      have hunion : (univ.filter fun Z : Fin N → Bool => Z q₀ = true) ∪
          (univ.filter fun Z : Fin N → Bool => Z q₀ = false) = univ := by
        ext Z; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; cases Z q₀ <;> simp
      have htot : measureProb (Circuit.eval (Circuit.ofCodes N (stage1 n ++ stage2)) (ket X1))
            (univ.filter fun Z : Fin N → Bool => Z q₀ = true) +
          measureProb (Circuit.eval (Circuit.ofCodes N (stage1 n ++ stage2)) (ket X1))
            (univ.filter fun Z : Fin N → Bool => Z q₀ = false) = 1 := by
        unfold measureProb
        rw [← sum_union hdisj, hunion, ← measureProb, measureProb_univ,
          Quantum.Circuit.norm_eval, norm_ket, one_pow]
      linarith

/-- **Theorem (Section 5)**: If `L : Set (List Bool)` has constant quantum instance complexity
`QicTimeBounded L t x ≤ c` for all sufficiently long inputs `x` (where `t` is polynomially bounded
and polynomial-time computable in unary), then `L ∈ BQP encBits`. -/
theorem mem_BQP_of_QicTimeBounded_le_const {L : Set (List Bool)} {t : ℕ → ℕ}
    (_ht_poly : PolynomiallyBounded t) (ht_comp : ComputableInPolyTime t encUnary encUnary)
    {c N₀ : ℕ} (hle : ∀ x : List Bool, N₀ ≤ x.length → QicTimeBounded L t x ≤ c) :
    L ∈ BQP encBits := by
  classical
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := QicTimeBounded_le_natCast_iff_exists_gap L t c
  let δ₀ : ℝ := min ε₀ (1 / 2)
  have hδ0 : 0 < δ₀ := lt_min hε₀_pos (by norm_num)
  have hδ1 : δ₀ ≤ 1 / 2 := min_le_right _ _
  have hδ_cons : ∀ x : List Bool, N₀ ≤ x.length → QicTimeBoundedWithGap L t δ₀ x ≤ c :=
    fun x hx => (QicTimeBoundedWithGap_mono_eps hδ0.le (min_le_left _ _) x).trans (hε₀ x (hle x hx))
  let validP : List (List Bool) :=
    (allBitsLe c).filter fun P => decide (QuantumLConsistent L t δ₀ P)
  have hS_pos : 0 < validP.length := by
    obtain ⟨P, hlen, hcons, _⟩ :=
      QicTimeBoundedWithGap_le_natCast_iff.mp (hδ_cons (List.replicate N₀ false) (by simp))
    exact List.length_pos_of_mem
      (List.mem_filter.mpr ⟨mem_allBitsLe_of_length_le hlen, decide_eq_true hcons⟩)
  let r : ℕ := Nat.ceil (1 / (2 * δ₀ ^ 2)) * (validP.length + 3)
  let table : List (List Bool) :=
    (allBitsLe N₀).filter fun x => decide (x.length < N₀ ∧ x ∈ L)
  refine mem_BQP_of_validP ht_comp N₀ δ₀ hδ0 hδ1 validP r hS_pos
    (error_bound_union_const validP.length hδ0 hδ1)
    (fun s => of_decide_eq_true (List.mem_filter.mp (List.getElem_mem s.2)).2)
    (fun x hx => ?_) table (fun x hx => by simp [table, mem_allBitsLe_of_length_le hx.le, hx])
  obtain ⟨P, hlen, hcons, U', hgenU', hU'true⟩ :=
    QicTimeBoundedWithGap_le_natCast_iff.mp (hδ_cons x hx)
  have hP_mem : P ∈ validP :=
    List.mem_filter.mpr ⟨mem_allBitsLe_of_length_le hlen, decide_eq_true hcons⟩
  obtain ⟨s_val, hs_lt, hs_eq⟩ := List.getElem_of_mem hP_mem
  exact ⟨⟨s_val, hs_lt⟩, U', hs_eq ▸ hgenU', hU'true⟩

/-- **Section 5 Observation**: If `L ∉ BQP encBits`, then for every constant `c` and every
polynomial-time computable polynomial bound `t`, there exist infinitely many strings `x` with
`QicTimeBounded L t x > c`. -/
theorem QicTimeBounded_gt_const_of_not_mem_BQP {L : Set (List Bool)}
    (hL : L ∉ BQP encBits) {t : ℕ → ℕ} (ht_poly : PolynomiallyBounded t)
    (ht_comp : ComputableInPolyTime t encUnary encUnary) (c N₀ : ℕ) :
    ∃ x : List Bool, N₀ ≤ x.length ∧ (c : ℕ∞) < QicTimeBounded L t x := by
  by_contra h
  push Not at h
  exact hL (mem_BQP_of_QicTimeBounded_le_const ht_poly ht_comp h)

/-- **Section 5 Equivalence**: A binary language `L` belongs to `BQP` iff there exist a constant
`c` and a polynomial time bound `t` such that `QicTimeBounded L t x ≤ c` for all `x`. -/
theorem mem_BQP_iff_exists_poly_const_QicTimeBounded (L : Set (List Bool)) :
    L ∈ BQP encBits ↔
      ∃ (c : ℕ) (t : ℕ → ℕ), PolynomiallyBounded t ∧ ComputableInPolyTime t encUnary encUnary ∧
        ∀ x : List Bool, QicTimeBounded L t x ≤ c := by
  constructor
  · intro hL
    obtain ⟨c, C, D, hqic⟩ := BQP_subset_Qic_const Decoder.bits hL
    have hL_eq : (encBits '' L) = L := by
      ext x
      simp [encBits_apply]
    rw [hL_eq] at hqic
    refine ⟨c, fun n => C * (n + 1) ^ D, by fun_prop, by fun_prop, hqic⟩
  · rintro ⟨c, t, ht_poly, ht_comp, hle⟩
    exact mem_BQP_of_QicTimeBounded_le_const ht_poly ht_comp (N₀ := 0) fun x _ => hle x

end Papers.arxiv_2510_01953
