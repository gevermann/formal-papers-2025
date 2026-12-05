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

public import Papers.arxiv_2510_01953.PruningBFS
public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
public import CslibFrontier.Foundations.Data.BitString.WordCount

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Output
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 4, Part 1: Logarithmic `Qic` Lower Bound for `SAT` under `NP ⊈ BQP`

This module constructs the multi-round BFS quantum pruning algorithm for `SAT` assuming a
logarithmic fixed-gap upper bound `QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ x ≤ C * log |x|`,
yielding **Theorem 4, Part 1**:
* `qicWithGap_sat_omega_log_of_not_NP_subset_BQP`: if `NP ⊈ BQP`, then for every constant `C`,
  every polynomially bounded polytime-computable `t`, and every fixed gap `ε₀ > 0`, there exist
  infinitely many formulas `φ` with `C * Nat.log 2 (encCNF φ).length < QicTimeBoundedWithGap ...`.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM GateCode Finset

/-! ### Section 1: Logarithmic Bitstring Enumeration & Lexicographic Order Bridge -/

/-- Enumerate all bitstrings of length at most `B` in length-increasing order. -/
@[expose] def allEnumBitsLe (B : ℕ) : List (List Bool) :=
  (List.range (B + 1)).flatMap Cslib.BitString.enumList

theorem mem_allEnumBitsLe {B : ℕ} {w : List Bool} :
    w ∈ allEnumBitsLe B ↔ w.length ≤ B := by
  simp only [allEnumBitsLe, List.mem_flatMap, List.mem_range, Cslib.BitString.mem_enumList]
  exact ⟨fun ⟨k, hk, hlen⟩ => by omega, fun hw => ⟨w.length, by omega, rfl⟩⟩

theorem length_allEnumBitsLe_pos (B : ℕ) : 0 < (allEnumBitsLe B).length :=
  List.length_pos_of_mem (mem_allEnumBitsLe.mpr (by simp : ([] : List Bool).length ≤ B))

theorem length_allEnumBitsLe_le (B : ℕ) : (allEnumBitsLe B).length ≤ 2 ^ (B + 1) := by
  induction B with
  | zero => decide
  | succ B ih =>
    have hsp : allEnumBitsLe (B + 1) = allEnumBitsLe B ++ Cslib.BitString.enumList (B + 1) := by
      simp [allEnumBitsLe, List.range_succ, List.flatMap_append]
    rw [hsp, List.length_append, Cslib.BitString.length_enumList, Nat.pow_succ]
    omega

theorem computableInPolyTime_allEnumBitsLe {B : ℕ → ℕ} {C' : ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hBle : ∀ n, B n ≤ C' * (Nat.log 2 n + 1)) :
    ComputableInPolyTime (fun n => allEnumBitsLe (B n)) encUnary (encList encBits) := by
  let sliceFn : ℕ × ℕ → List (List Bool) := fun p => Cslib.BitString.enumList (min p.2 (B p.1))
  have hcount : ComputableInPolyTime (fun p : ℕ × ℕ => min p.2 (B p.1))
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_min.comp ((ComputableInPolyTime.snd _ _).prod (hB.comp (.fst _ _)))
  have hslice : ComputableInPolyTime sliceFn (encPair encUnary encUnary) (encList encBits) := by
    refine ComputableInPolyTime.bitsEnumList_of_le_mul_log (c := C') hcount fun p => ?_
    have hlog : Nat.log 2 p.1 ≤ Nat.log 2 (encPair encUnary encUnary p).length := by
      refine Nat.log_mono_right ?_
      simp [encPair_apply, length_frame, encUnary_apply]
      omega
    have hm : min p.2 (B p.1) ≤ B p.1 := min_le_right _ _
    exact hm.trans ((hBle p.1).trans (Nat.mul_le_mul_left C' (Nat.add_le_add_right hlog 1)))
  have hflat : ComputableInPolyTime
      (fun n => (List.range (B n + 1)).flatMap fun k => sliceFn (n, k))
      encUnary (encList encBits) :=
    ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp (hB.unary_add' (.const 1))) hslice
  have heq : (fun n => (List.range (B n + 1)).flatMap fun k => sliceFn (n, k)) =
      fun n => allEnumBitsLe (B n) := by
    funext n
    unfold allEnumBitsLe
    rw [List.flatMap_eq_foldl, List.flatMap_eq_foldl]
    have hmap : (List.range (B n + 1)).map (fun k => sliceFn (n, k)) =
        (List.range (B n + 1)).map Cslib.BitString.enumList :=
      List.map_congr_left fun k hk => by
        have hk' : k ≤ B n := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
        simp [sliceFn, min_eq_left hk']
    simp only [← List.foldl_map] at *
    exact congrArg (List.foldl (· ++ ·) []) hmap
  rwa [heq] at hflat

theorem wordLt_eq_lexLt {xs ys : List Bool} (hlen : xs.length = ys.length) :
    Cslib.BitString.wordLt xs ys = lexLt xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [Cslib.BitString.wordLt, lexLt_nil_left]
    | cons _ _ => simp at hlen
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      have hsub : xs.length = ys.length := by simpa using hlen
      have hsub_fn :
          (fun i =>
            ((List.range i).all fun j => (a :: xs).getD j false == (b :: ys).getD j false) &&
              (!(a :: xs).getD i false && (b :: ys).getD i false)) ∘ Nat.succ =
          fun i => (a == b) && (((List.range i).all fun j => xs.getD j false == ys.getD j false) &&
            (!xs.getD i false && ys.getD i false)) := by
        funext i
        simp only [Function.comp_apply, List.range_succ_eq_map, List.all_cons, List.all_map,
          List.getD_cons_zero, List.getD_cons_succ, Bool.and_assoc]
        congr 2
      have h0 : Cslib.BitString.wordLt (a :: xs) (b :: ys) =
          ((!a && b) || ((a == b) && Cslib.BitString.wordLt xs ys)) := by
        simp only [Cslib.BitString.wordLt, List.length_cons, List.range_succ_eq_map,
          List.any_cons, List.any_map, List.range_zero, List.all_nil, Bool.true_and,
          List.getD_cons_zero]
        rw [hsub_fn]
        cases ha : (a == b) <;> simp
      rw [h0, ih hsub]
      cases a <;> cases b <;> simp [lexLt_cons]

theorem satPadLen_le_two_pow (n : ℕ) :
    satPadLen n ≤ 2 ^ (2 * Nat.log 2 n + 10) := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := by
    by_cases hn : n = 0
    · subst hn; norm_num
    · exact Nat.lt_pow_succ_log_self (by omega) n
  have hsq : (n + 1) ^ 2 ≤ 2 ^ (2 * Nat.log 2 n + 2) := by
    calc (n + 1) ^ 2 ≤ (2 ^ (Nat.log 2 n + 1)) ^ 2 := Nat.pow_le_pow_left hlt 2
      _ = 2 ^ (2 * Nat.log 2 n + 2) := by rw [← Nat.pow_mul]; ring_nf
  have h1 : 1 ≤ 2 ^ (2 * Nat.log 2 n + 2) := Nat.one_le_pow _ _ two_pos
  have h28 : 2 ^ (2 * Nat.log 2 n + 10) = 256 * 2 ^ (2 * Nat.log 2 n + 2) := by
    rw [show 2 * Nat.log 2 n + 10 = (2 * Nat.log 2 n + 2) + 8 by omega, pow_add]
    ring
  rw [satPadLen_eq, h28]
  omega

theorem natLog2_satPadLen_le (n : ℕ) :
    Nat.log 2 (satPadLen n) ≤ 10 * (Nat.log 2 n + 1) := by
  have h1 : Nat.log 2 (satPadLen n) ≤ 2 * Nat.log 2 n + 10 :=
    (Nat.log_mono_right (satPadLen_le_two_pow n)).trans
      (by rw [Nat.log_pow (by omega)])
  omega

@[fun_prop]
theorem computableInPolyTime_satPadLen :
    ComputableInPolyTime satPadLen encUnary encUnary := by
  rw [show satPadLen = fun n => 10 * (n + 1) ^ 2 + 231 from funext satPadLen_eq]
  fun_prop

/-- Programs up to length `C * Nat.log 2 (satPadLen n)`. -/
@[expose] def logProgs (C n : ℕ) : List (List Bool) :=
  allEnumBitsLe (C * Nat.log 2 (satPadLen n))

/-- Number of programs in `logProgs C n`. -/
@[expose] def logProgsLen (C n : ℕ) : ℕ :=
  (logProgs C n).length

theorem logProgs_eq (C n : ℕ) :
    logProgs C n = allEnumBitsLe (C * Nat.log 2 (satPadLen n)) := rfl

theorem logProgsLen_eq (C n : ℕ) :
    logProgsLen C n = (logProgs C n).length := rfl

theorem computableInPolyTime_logProgs (C : ℕ) :
    ComputableInPolyTime (fun n => logProgs C n) encUnary (encList encBits) := by
  have hlog : ComputableInPolyTime (fun n => C * Nat.log 2 (satPadLen n)) encUnary encUnary :=
    (ComputableInPolyTime.const C).unary_mul'
      (computableInPolyTime_natLog2 computableInPolyTime_satPadLen fun n => by
        rw [satPadLen_eq]; omega)
  exact computableInPolyTime_allEnumBitsLe hlog (C' := 10 * C) fun n => by
    have h := natLog2_satPadLen_le n
    calc C * Nat.log 2 (satPadLen n) ≤ C * (10 * (Nat.log 2 n + 1)) := Nat.mul_le_mul_left C h
      _ = 10 * C * (Nat.log 2 n + 1) := by ring

attribute [irreducible] logProgs

theorem computableInPolyTime_logProgsLen (C : ℕ) :
    ComputableInPolyTime (fun n => logProgsLen C n) encUnary encUnary := by
  convert (ComputableInPolyTime.length_list encBits).comp
    (computableInPolyTime_logProgs C)
  rfl

attribute [irreducible] logProgsLen

/-! ### Section 2: BFS Query Preparation, Lex-Max Selection, and Final SAT Verifier -/

/-- Exact distinct-variable evaluator matching `assignPrefix` ordering. -/
@[expose] def evalDistinctVars (φ : CNF ℕ) (b : List Bool) : Bool :=
  φ.eval fun u => b.getD (φ.distinctVars.idxOf u) false

theorem computableInPolyTime_evalDistinctVars :
    ComputableInPolyTime (fun p : CNF ℕ × List Bool => evalDistinctVars p.1 p.2)
      (encPair encCNF encBits) encBool := by
  unfold evalDistinctVars
  have hφ : ComputableInPolyTime (fun p : CNF ℕ × List Bool => p.1)
      (encPair encCNF encBits) (encCNFOver encNat) := .fst _ _
  apply CNF.computableInPolyTime_eval (encV := encNat) hφ
  have hvars : ComputableInPolyTime (fun p : (CNF ℕ × List Bool) × ℕ => p.1.1.distinctVars)
      (encPair (encPair encCNF encBits) encNat) (encList encNat) :=
    SAT.computableInPolyTime_distinctVars.comp (.comp (.fst _ _) (.fst _ _))
  have hidx := ComputableInPolyTime.idxOfWithInput hvars
    (ComputableInPolyTime.snd (encPair encCNF encBits) encNat)
  exact ComputableInPolyTime.bitsGetDWithInput
    ((ComputableInPolyTime.snd encCNF encBits).comp (.fst _ _)) hidx false

theorem mem_SAT_iff_exists_evalDistinctVars (φ : CNF ℕ) :
    φ ∈ SAT ↔
      ∃ b : List Bool, b.length = φ.distinctVars.length ∧ evalDistinctVars φ b = true := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨φ.distinctVars.map σ, List.length_map .., ?_⟩
    refine (CNF.eval_congr fun u hu => ?_).trans hσ
    have hd : u ∈ φ.distinctVars := CNF.mem_distinctVars.mpr hu
    simp [List.getD_eq_getElem?_getD, List.idxOf_lt_length_iff.mpr hd]
  · rintro ⟨b, _, hb⟩
    exact ⟨_, hb⟩

/-- Pick the lexicographically largest candidate in `cands` using `Cslib.BitString.wordLt`. -/
@[expose] def pickWordMax (acc : Option (List Bool)) (cand : List Bool) : Option (List Bool) :=
  match acc with
  | none => some cand
  | some cur => if Cslib.BitString.wordLt cur cand then some cand else some cur

theorem foldl_pickWordMax_mem {l : List (List Bool)} {init a : List Bool}
    (h : l.foldl pickWordMax (some init) = some a) : a = init ∨ a ∈ l := by
  induction l generalizing init with
  | nil => simp only [List.foldl_nil, Option.some.injEq] at h; exact Or.inl h.symm
  | cons x xs ih =>
    simp only [List.foldl_cons, pickWordMax] at h
    split_ifs at h
    · rcases ih h with rfl | hx
      · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ hx)
    · rcases ih h with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hx)

theorem foldl_pickWordMax_none_mem {l : List (List Bool)} {a : List Bool}
    (h : l.foldl pickWordMax none = some a) : a ∈ l := by
  cases l with
  | nil => simp at h
  | cons x xs =>
    simp only [List.foldl_cons, pickWordMax] at h
    rcases foldl_pickWordMax_mem h with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hx

theorem foldl_pickWordMax_eq_some_of_max {l : List (List Bool)} {len : ℕ}
    (hlen : ∀ b ∈ l, b.length = len) {b₀ : List Bool} (hb₀ : b₀ ∈ l)
    (hmax : ∀ b ∈ l, lexLt b₀ b = false) :
    l.foldl pickWordMax none = some b₀ := by
  have hgen : ∀ (m : List (List Bool)) (acc : Option (List Bool)),
      (∀ b ∈ m, b.length = len) →
      (∀ c, acc = some c → c.length = len ∧ lexLt b₀ c = false) →
      (∀ b ∈ m, lexLt b₀ b = false) →
      (acc = some b₀ ∨ b₀ ∈ m) →
      m.foldl pickWordMax acc = some b₀ := by
    intro m
    induction m with
    | nil =>
      intro acc _ hacc _ hor
      rcases hor with rfl | hmem
      · rfl
      · cases hmem
    | cons x xs ih =>
      intro acc hmlen hacc hmmax hor
      have hx_len : x.length = len := hmlen x List.mem_cons_self
      have hx_max : lexLt b₀ x = false := hmmax x List.mem_cons_self
      have hxs_len : ∀ b ∈ xs, b.length = len := fun b hb => hmlen b (List.mem_cons_of_mem _ hb)
      have hxs_max : ∀ b ∈ xs, lexLt b₀ b = false :=
        fun b hb => hmmax b (List.mem_cons_of_mem _ hb)
      simp only [List.foldl_cons]
      refine ih (pickWordMax acc x) hxs_len ?_ hxs_max ?_
      · intro c hc
        cases acc with
        | none =>
          simp only [pickWordMax, Option.some.injEq] at hc
          subst hc
          exact ⟨hx_len, hx_max⟩
        | some cur =>
          obtain ⟨hcur_len, hcur_max⟩ := hacc cur rfl
          simp only [pickWordMax] at hc
          split_ifs at hc <;> obtain rfl := Option.some.inj hc
          · exact ⟨hx_len, hx_max⟩
          · exact ⟨hcur_len, hcur_max⟩
      · rcases hor with rfl | hmem
        · refine Or.inl ?_
          simp only [pickWordMax]
          have hb₀_len : b₀.length = len := hlen b₀ hb₀
          rw [wordLt_eq_lexLt (hb₀_len.trans hx_len.symm), hx_max]
          rfl
        · rcases List.mem_cons.mp hmem with rfl | hxs
          · refine Or.inl ?_
            cases acc with
            | none => rfl
            | some cur =>
              obtain ⟨hcur_len, hcur_max⟩ := hacc cur rfl
              simp only [pickWordMax]
              by_cases hcur_eq : cur = b₀
              · subst hcur_eq
                rw [wordLt_eq_lexLt rfl, lexLt_irrefl]
                simp
              · have hlt_cb : lexLt cur b₀ = true := by
                  rcases lexLt_trichotomous (hcur_len.trans (hlen b₀ hb₀).symm) with h | h | h
                  · exact h
                  · exact absurd h hcur_eq
                  · rw [hcur_max] at h; cases h
                rw [wordLt_eq_lexLt (hcur_len.trans (hlen b₀ hb₀).symm), hlt_cb]
                simp
          · exact Or.inr hxs
  exact hgen l none hlen (fun _ h => by cases h) hmax (Or.inr hb₀)

/-- Prefix extracted from slot `s` of `stateBits` (width `n` per slot) truncated to `k`. -/
@[expose] def slotPref (n k : ℕ) (stateBits : List Bool) (s : ℕ) : List Bool :=
  ((stateBits.drop (s * n)).take n).take k

/-- Candidate list of `2 * S` length-`(k + 1)` prefixes constructed from `S` slots. -/
@[expose] def bfsCandidates (n k S : ℕ) (stateBits : List Bool) : List (List Bool) :=
  (List.range S).flatMap fun s =>
    let pref := slotPref n k stateBits s
    [pref ++ [false], pref ++ [true]]

/-- Decoded `k` selector and `ys` CNF query targets for `bfsPrepFn`. -/
@[expose] def bfsQueryYs (n : ℕ) (S : ℕ) (inBits : List Bool) : List (List Bool) :=
  let x := inBits.take n
  let k := ((inBits.drop n).take n).count true
  let stateBits := inBits.drop (2 * n)
  let cands := bfsCandidates n k S stateBits
  let φ := cnfDecoder.decode x
  let M := satPadLen n
  cands.map fun b => encCNF (padCNFTo (assignPrefix φ b) M)

/-- Classical preparation function for Theorem 4 Part 1 BFS pruning. -/
@[expose] noncomputable def bfsPrepFn (C : ℕ) (t : ℕ → ℕ) (n : ℕ) (inBits : List Bool) :
    List Bool :=
  let progs := logProgs C n
  let ys := bfsQueryYs n (logProgsLen C n) inBits
  let M := satPadLen n
  let W := max 2 (M + t M)
  let K := t M
  ((progs.flatMap fun P =>
    ys.map fun y =>
      simQueryInp W K (parseSimCircuit P y (t M) (max 2 M) W K).2 y)).flatten

/-- Select the `p`-th slot from accepted candidates using `pickWordMax`. -/
@[expose] def bfsSelSlot (n S : ℕ) (cands : List (List Bool)) (cBits aBits : List Bool)
    (p : ℕ) : List Bool :=
  let baseIdx := p * (2 * S)
  let accepted := ((List.range (2 * S)).filter fun j =>
    cBits.getD (baseIdx + j) false && aBits.getD (baseIdx + j) false).map fun j =>
      cands.getD j []
  match accepted.foldl pickWordMax none with
  | none => List.replicate n false
  | some b => (b ++ List.replicate n false).take n

/-- Classical selection function for Theorem 4 Part 1 BFS pruning. -/
@[expose] def bfsSelFn (C : ℕ) (n : ℕ) (selIn : List Bool) : List Bool :=
  let S := logProgsLen C n
  let inW := 2 * n + S * n
  let inBits := selIn.take inW
  let x := inBits.take n
  let k := ((inBits.drop n).take n).count true
  let stateBits := (inBits.drop (2 * n)).take (S * n)
  let cBits := (selIn.drop inW).take (S * (2 * S))
  let aBits := (selIn.drop (inW + S * (2 * S))).take (S * (2 * S))
  let φ := cnfDecoder.decode x
  if decide (encCNF φ = x ∧ k < φ.distinctVars.length) then
    let cands := bfsCandidates n k S stateBits
    ((List.range S).map (bfsSelSlot n S cands cBits aBits)).flatten
  else
    (stateBits ++ List.replicate (S * n) false).take (S * n)

/-- Classical final verification function: decodes `φ` from `x` and checks if `encCNF φ = x` and
some slot in `stateBits` (truncated to `φ.distinctVars.length`) satisfies `φ`. -/
@[expose] def bfsFinalFn (C : ℕ) (n : ℕ) (finIn : List Bool) : List Bool :=
  let S := logProgsLen C n
  let x := finIn.take n
  let stateBits := finIn.drop n
  let φ := cnfDecoder.decode x
  let ok := decide (encCNF φ = x) &&
    (List.range S).any fun p =>
      evalDistinctVars φ (((stateBits.drop (p * n)).take n).take φ.distinctVars.length)
  [ok]

private theorem computableInPolyTime_bfsCandidates {α : Type} {enc : α ↪ List Bool}
    {n k S : α → ℕ} {st : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hS : ComputableInPolyTime S enc encUnary) (hst : ComputableInPolyTime st enc encBits) :
    ComputableInPolyTime (fun a => bfsCandidates (n a) (k a) (S a) (st a))
      enc (encList encBits) := by
  refine (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hS) ?_).of_enc_eq
    fun _ => rfl
  have ha : ComputableInPolyTime (fun q : α × ℕ => q.1) (encPair enc encUnary) enc := .fst _ _
  have hs : ComputableInPolyTime (fun q : α × ℕ => q.2) (encPair enc encUnary) encUnary := .snd _ _
  have hpref : ComputableInPolyTime
      (fun q : α × ℕ => slotPref (n q.1) (k q.1) (st q.1) q.2)
      (encPair enc encUnary) encBits := by
    unfold slotPref
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput (hst.comp ha)
          (hs.unary_mul' (hn.comp ha))) (hn.comp ha)) (hk.comp ha)
  have hf0 := ComputableInPolyTime.bitsAppend hpref (.const [false])
  have hf1 := ComputableInPolyTime.bitsAppend hpref (.const [true])
  exact (ComputableInPolyTime.cons encBits).comp
    (hf0.prod ((ComputableInPolyTime.cons encBits).comp (hf1.prod (.const []))))

private theorem computableInPolyTime_bfsQueryYs {α : Type} {enc : α ↪ List Bool}
    {n S : α → ℕ} {inBits : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hS : ComputableInPolyTime S enc encUnary)
    (hin : ComputableInPolyTime inBits enc encBits) :
    ComputableInPolyTime (fun a => bfsQueryYs (n a) (S a) (inBits a)) enc (encList encBits) := by
  have hx := ComputableInPolyTime.bitsTakeWithInput hin hn
  have hk := ComputableInPolyTime.bitsCountWithInput
    (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hin hn) hn) (.const true)
  have hst := ComputableInPolyTime.bitsDropWithInput hin
    ((ComputableInPolyTime.const 2).unary_mul' hn)
  have hcands := computableInPolyTime_bfsCandidates hn hk hS hst
  have hφ := cnfDecoder.computableInPolyTime.comp hx
  have hM := computableInPolyTime_satPadLen.comp hn
  refine (ComputableInPolyTime.mapWithInput hcands ?_).of_enc_eq fun _ => rfl
  have ha : ComputableInPolyTime (fun q : α × List Bool => q.1) (encPair enc encBits) enc :=
    .fst _ _
  have hb : ComputableInPolyTime (fun q : α × List Bool => q.2) (encPair enc encBits) encBits :=
    .snd _ _
  have hasg := computableInPolyTime_assignPrefix (hφ.comp ha) hb
  have hpad := computableInPolyTime_padCNFTo hasg (hM.comp ha)
  exact (ComputableInPolyTime.of_eq (f := encCNF) fun _ => rfl).comp hpad

private noncomputable def bfsPrepY (t : ℕ → ℕ)
    (q : (ℕ × List Bool) × List Bool) (y : List Bool) : List Bool :=
  let M := satPadLen q.1.1
  let W := max 2 (M + t M)
  simQueryInp W (t M) (parseSimCircuit q.2 y (t M) (max 2 M) W (t M)).2 y

private noncomputable def bfsPrepStep (C : ℕ) (t : ℕ → ℕ)
    (p : ℕ × List Bool) (P : List Bool) : List (List Bool) :=
  (bfsQueryYs p.1 (logProgsLen C p.1) p.2).map (bfsPrepY t (p, P))

theorem computableInPolyTime_bfsPrepFn (C : ℕ) {t : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => bfsPrepFn C t p.1 p.2)
      (encPair encUnary encBits) encBits := by
  let encP := encPair encUnary encBits
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encP encUnary := .fst _ _
  have hin : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) encP encBits := .snd _ _
  have hprogs : ComputableInPolyTime
      (fun p : ℕ × List Bool => logProgs C p.1)
      encP (encList encBits) := (computableInPolyTime_logProgs C).comp hn
  have hS : ComputableInPolyTime
      (fun p : ℕ × List Bool => logProgsLen C p.1)
      encP encUnary := (computableInPolyTime_logProgsLen C).comp hn
  have hys := computableInPolyTime_bfsQueryYs hn hS hin
  have hM := computableInPolyTime_satPadLen.comp hn
  have hK : ComputableInPolyTime (fun p : ℕ × List Bool => t (satPadLen p.1)) encP encUnary :=
    ht.comp hM
  have hW : ComputableInPolyTime (fun p : ℕ × List Bool => max 2 (satPadLen p.1 +
    t (satPadLen p.1)))
      encP encUnary := by
    have hsum := hM.unary_add' hK
    have hlt := ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 2).prod hsum)
    exact (ComputableInPolyTime.ite' hlt hsum (.const 2)).of_enc_eq fun p => by
      by_cases h : 2 < satPadLen p.1 + t (satPadLen p.1)
      · simp [h, max_eq_right h.le]
      · simp [h, max_eq_left (Nat.le_of_not_lt h)]
  have hM2 : ComputableInPolyTime (fun p : ℕ × List Bool => max 2 (satPadLen p.1))
      encP encUnary := by
    have hlt := ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 2).prod hM)
    exact (ComputableInPolyTime.ite' hlt hM (.const 2)).of_enc_eq fun p => by
      by_cases h : 2 < satPadLen p.1
      · simp [h, max_eq_right h.le]
      · simp [h, max_eq_left (Nat.le_of_not_lt h)]
  have hinner : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => bfsPrepStep C t q.1 q.2)
      (encPair encP encBits) (encList encBits) := by
    have hq1 : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.1)
        (encPair encP encBits) encP := .fst _ _
    have hP : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.2)
        (encPair encP encBits) encBits := .snd _ _
    have hyFn : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List Bool) × List Bool => bfsPrepY t r.1 r.2)
        (encPair (encPair encP encBits) encBits) encBits := by
      have hr1 : ComputableInPolyTime (fun r : ((ℕ × List Bool) × List Bool) × List Bool => r.1)
          (encPair (encPair encP encBits) encBits) (encPair encP encBits) := .fst _ _
      have hy : ComputableInPolyTime (fun r : ((ℕ × List Bool) × List Bool) × List Bool => r.2)
          (encPair (encPair encP encBits) encBits) encBits := .snd _ _
      have hp := hq1.comp hr1
      have hparse := computableInPolyTime_parseSimCircuit (hP.comp hr1) hy
        (hK.comp hp) (hM2.comp hp) (hW.comp hp) (hK.comp hp)
      convert computableInPolyTime_simQueryInp (hW.comp hp) (hK.comp hp) hparse.snd' hy
      rfl
    exact (ComputableInPolyTime.mapWithInput (hys.comp hq1) hyFn).of_enc_eq fun _ => rfl
  have hall := ComputableInPolyTime.flatMapWithInput hprogs hinner
  convert ComputableInPolyTime.bitsFlatten hall
  rfl

private theorem computableInPolyTime_pickWordMax :
    ComputableInPolyTime (fun p : Option (List Bool) × List Bool => pickWordMax p.1 p.2)
      (encPair (encOption encBits) encBits) (encOption encBits) := by
  have ha : ComputableInPolyTime (fun p : Option (List Bool) × List Bool => p.1)
      (encPair (encOption encBits) encBits) (encOption encBits) := .fst _ _
  have hc : ComputableInPolyTime (fun p : Option (List Bool) × List Bool => p.2)
      (encPair (encOption encBits) encBits) encBits := .snd _ _
  have hisNone : ComputableInPolyTime (fun p : Option (List Bool) × List Bool => p.1.isNone)
      (encPair (encOption encBits) encBits) encBool :=
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome ha)).of_enc_eq
      fun p => by rcases p with ⟨_ | v, _⟩ <;> rfl
  have hcur := ComputableInPolyTime.optionGetDWithInput ha (.const [])
  have hlt := ComputableInPolyTime.bitsWordLt hcur hc
  have hthen := (ComputableInPolyTime.optionSome encBits).comp hc
  have helse := (ComputableInPolyTime.optionSome encBits).comp hcur
  exact (ComputableInPolyTime.ite' hisNone hthen
    (ComputableInPolyTime.ite' hlt hthen helse)).of_enc_eq fun p => by
      rcases p with ⟨_ | cur, cand⟩ <;> simp [pickWordMax]

private theorem computableInPolyTime_bfsSelSlot {α : Type} {enc : α ↪ List Bool}
    {n S : α → ℕ} {cands : α → List (List Bool)} {cBits aBits : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hS : ComputableInPolyTime S enc encUnary)
    (hcands : ComputableInPolyTime cands enc (encList encBits))
    (hcB : ComputableInPolyTime cBits enc encBits)
    (haB : ComputableInPolyTime aBits enc encBits) :
    ComputableInPolyTime (fun q : α × ℕ => bfsSelSlot (n q.1) (S q.1) (cands q.1)
      (cBits q.1) (aBits q.1) q.2) (encPair enc encUnary) encBits := by
  let encQ := encPair enc encUnary
  have hq1 : ComputableInPolyTime (fun q : α × ℕ => q.1) encQ enc := .fst _ _
  have hp : ComputableInPolyTime (fun q : α × ℕ => q.2) encQ encUnary := .snd _ _
  have h2S := (ComputableInPolyTime.const 2).unary_mul' (hS.comp hq1)
  have hbase := hp.unary_mul' h2S
  have hfilt : ComputableInPolyTime (fun q : α × ℕ =>
      (List.range (2 * S q.1)).filter fun j =>
        (cBits q.1).getD (q.2 * (2 * S q.1) + j) false &&
        (aBits q.1).getD (q.2 * (2 * S q.1) + j) false) encQ (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp h2S) ?_
    have hr1 : ComputableInPolyTime (fun r : (α × ℕ) × ℕ => r.1) (encPair encQ encUnary) encQ :=
      .fst _ _
    have hj : ComputableInPolyTime (fun r : (α × ℕ) × ℕ => r.2) (encPair encQ encUnary) encUnary :=
      .snd _ _
    have hidx := (hbase.comp hr1).unary_add' hj
    have hb1 := ComputableInPolyTime.bitsGetDWithInput (hcB.comp (hq1.comp hr1)) hidx false
    have hb2 := ComputableInPolyTime.bitsGetDWithInput (haB.comp (hq1.comp hr1)) hidx false
    exact ComputableInPolyTime.bool_and.comp (hb1.prod hb2)
  have hacc : ComputableInPolyTime (fun q : α × ℕ =>
      ((List.range (2 * S q.1)).filter fun j =>
        (cBits q.1).getD (q.2 * (2 * S q.1) + j) false &&
        (aBits q.1).getD (q.2 * (2 * S q.1) + j) false).map fun j =>
          (cands q.1).getD j []) encQ (encList encBits) := by
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hr1 : ComputableInPolyTime (fun r : (α × ℕ) × ℕ => r.1) (encPair encQ encUnary) encQ :=
      .fst _ _
    have hj : ComputableInPolyTime (fun r : (α × ℕ) × ℕ => r.2) (encPair encQ encUnary) encUnary :=
      .snd _ _
    exact ComputableInPolyTime.listGetDWithInput (hcands.comp (hq1.comp hr1)) hj []
  obtain ⟨cL, dL, hL⟩ := hacc.polyBounded_length.exists_le
  have hfold : ComputableInPolyTime (fun q : α × ℕ =>
      (((List.range (2 * S q.1)).filter fun j =>
        (cBits q.1).getD (q.2 * (2 * S q.1) + j) false &&
        (aBits q.1).getD (q.2 * (2 * S q.1) + j) false).map fun j =>
          (cands q.1).getD j []).foldl pickWordMax none) encQ (encOption encBits) := by
    refine ComputableInPolyTime.foldl' (encL := encList encBits)
      (B := fun q => cL * ((encQ q).length + 1) ^ dL + 4) hacc (.const none)
      computableInPolyTime_pickWordMax
      (Turing.MultiTapeTM.PolyBounded.of_polynomiallyBounded
        (fun q => (encQ q).length) (bound := fun m => cL * (m + 1) ^ dL + 4) (by fun_prop))
      fun q i _ => ?_
    cases hres : ((_ : List (List Bool)).take i).foldl pickWordMax none with
    | none => simp [encOption_none]
    | some b =>
      have hbmem : b ∈ (_ : List (List Bool)) :=
        List.mem_of_mem_take (foldl_pickWordMax_none_mem hres)
      have h1 : (encOption encBits (some b)).length = (encBits b).length + 1 := by
        simp [encOption_some, encBits_apply]
      have h2 : (encBits b).length ≤ (encList encBits _).length :=
        SizedListEncoding.length_elem_le _ b hbmem
      have h3 := hL q
      omega
  have hisSome := ComputableInPolyTime.optionIsSome hfold
  have hnone := (ComputableInPolyTime.bitsReplicate false).comp (hn.comp hq1)
  have hsomeB := ComputableInPolyTime.optionGetDWithInput hfold (.const [])
  have hpadB := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend hsomeB hnone) (hn.comp hq1)
  exact (ComputableInPolyTime.ite' hisSome hpadB hnone).of_enc_eq fun q => by
    dsimp only [bfsSelSlot]
    cases (((List.range (2 * S q.1)).filter _).map _).foldl pickWordMax none <;> simp

private def bfsSelStep (C : ℕ) (p : ℕ × List Bool) (j : ℕ) : List Bool :=
  let S := logProgsLen C p.1
  let inW := 2 * p.1 + S * p.1
  let inBits := p.2.take inW
  let k := ((inBits.drop p.1).take p.1).count true
  let stateBits := (inBits.drop (2 * p.1)).take (S * p.1)
  let cBits := (p.2.drop inW).take (S * (2 * S))
  let aBits := (p.2.drop (inW + S * (2 * S))).take (S * (2 * S))
  bfsSelSlot p.1 S (bfsCandidates p.1 k S stateBits) cBits aBits j

theorem computableInPolyTime_bfsSelFn (C : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List Bool => bfsSelFn C p.1 p.2)
      (encPair encUnary encBits) encBits := by
  let encP := encPair encUnary encBits
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encP encUnary := .fst _ _
  have hsel : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) encP encBits := .snd _ _
  have hS : ComputableInPolyTime
      (fun p : ℕ × List Bool => logProgsLen C p.1)
      encP encUnary := (computableInPolyTime_logProgsLen C).comp hn
  have hinW := ((ComputableInPolyTime.const 2).unary_mul' hn).unary_add' (hS.unary_mul' hn)
  have hinBits := ComputableInPolyTime.bitsTakeWithInput hsel hinW
  have hx := ComputableInPolyTime.bitsTakeWithInput hinBits hn
  have hk := ComputableInPolyTime.bitsCountWithInput
    (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hinBits hn) hn) (.const true)
  have hst := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hinBits ((ComputableInPolyTime.const 2).unary_mul' hn))
    (hS.unary_mul' hn)
  have hQ := hS.unary_mul' ((ComputableInPolyTime.const 2).unary_mul' hS)
  have hcB := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hsel hinW) hQ
  have haB := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hsel (hinW.unary_add' hQ)) hQ
  have hφ := cnfDecoder.computableInPolyTime.comp hx
  have h1 := ((ComputableInPolyTime.of_eq (f := encCNF) fun _ => rfl).comp hφ).decide_eq' hx
  have hdvlen := (ComputableInPolyTime.length_list encNat).comp
    (SAT.computableInPolyTime_distinctVars.comp hφ)
  have h2 := ComputableInPolyTime.unary_lt.comp (hk.prod hdvlen)
  have hcond := (ComputableInPolyTime.bool_and.comp (h1.prod h2)).of_enc_eq fun p =>
    congrArg encBool (by simp only [Function.comp_def]; rfl)
  have hcands := computableInPolyTime_bfsCandidates hn hk hS hst
  have hslot : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => bfsSelStep C q.1 q.2)
      (encPair encP encUnary) encBits := by
    convert computableInPolyTime_bfsSelSlot hn hS hcands hcB haB
    rfl
  have hbranch1 := ComputableInPolyTime.bitsFlatten
    (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hS) hslot)
  have hbranch2 := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend hst
      ((ComputableInPolyTime.bitsReplicate false).comp (hS.unary_mul' hn)))
    (hS.unary_mul' hn)
  convert ComputableInPolyTime.ite' hcond hbranch1 hbranch2
  rfl

theorem computableInPolyTime_bfsFinalFn (C : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List Bool => bfsFinalFn C p.1 p.2)
      (encPair encUnary encBits) encBits := by
  let encP := encPair encUnary encBits
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encP encUnary := .fst _ _
  have hin : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) encP encBits := .snd _ _
  have hS : ComputableInPolyTime
      (fun p : ℕ × List Bool => logProgsLen C p.1)
      encP encUnary := (computableInPolyTime_logProgsLen C).comp hn
  have hx := ComputableInPolyTime.bitsTakeWithInput hin hn
  have hst := ComputableInPolyTime.bitsDropWithInput hin hn
  have hφ := cnfDecoder.computableInPolyTime.comp hx
  have heq := ((ComputableInPolyTime.of_eq (f := encCNF) fun _ => rfl).comp hφ).decide_eq' hx
  have hany : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (List.range (logProgsLen C p.1)).any fun q =>
        evalDistinctVars (cnfDecoder.decode (p.2.take p.1))
          ((((p.2.drop p.1).drop (q * p.1)).take p.1).take
            (cnfDecoder.decode (p.2.take p.1)).distinctVars.length))
      encP encBool := by
    refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hS) ?_
    have hq1 : ComputableInPolyTime (fun r : (ℕ × List Bool) × ℕ => r.1)
        (encPair encP encUnary) encP := .fst _ _
    have hq2 : ComputableInPolyTime (fun r : (ℕ × List Bool) × ℕ => r.2)
        (encPair encP encUnary) encUnary := .snd _ _
    have hφ' := hφ.comp hq1
    have hdvlen := (ComputableInPolyTime.length_list encNat).comp
      (SAT.computableInPolyTime_distinctVars.comp hφ')
    have hb := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput (hst.comp hq1)
          (hq2.unary_mul' (hn.comp hq1))) (hn.comp hq1)) hdvlen
    exact computableInPolyTime_evalDistinctVars.comp (hφ'.prod hb)
  have hok := ComputableInPolyTime.bool_and.comp (heq.prod hany)
  refine (ComputableInPolyTime.ite hok (.const (encOut := encBits) [true])
    (.const (encOut := encBits) [false])).of_enc_eq fun p => ?_
  simp only [bfsFinalFn, encBits_apply, Function.comp_def, List.drop_drop]
  generalize (decide (encCNF (cnfDecoder.decode (p.2.take p.1)) = p.2.take p.1) &&
    (List.range (logProgsLen C p.1)).any fun q =>
      evalDistinctVars (cnfDecoder.decode (p.2.take p.1))
        ((List.take p.1 (p.2.drop (p.1 + q * p.1))).take
          (cnfDecoder.decode (p.2.take p.1)).distinctVars.length)) = b
  cases b <;> rfl

/-! ### Section 3: Multi-Round Quantum BFS Pruning Family & SAT ∈ BQP -/

theorem getD_flatten_uniform {base : ℕ} (L : List (List Bool))
    (hL : ∀ z ∈ L, z.length = base) {q i : ℕ} (hq : q < L.length) (hi : i < base) :
    L.flatten.getD (q * base + i) false = (L[q]'hq).getD i false := by
  induction L generalizing q with
  | nil => cases hq
  | cons a L ih =>
    have ha : a.length = base := hL a List.mem_cons_self
    cases q with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
      exact List.getD_append a L.flatten false i (by rw [ha]; exact hi)
    | succ q =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [List.getD_append_right a L.flatten false _ (by rw [ha, Nat.succ_mul]; omega),
        ha, Nat.succ_mul]
      rw [show q * base + base + i - base = q * base + i by omega]
      exact ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)) (by simpa using hq)

theorem length_distinctVars_le (φ : CNF ℕ) :
    φ.distinctVars.length ≤ (encCNF φ).length := by
  classical
  have hsub : φ.distinctVars.toFinset ⊆ φ.vars.toFinset := fun v hv =>
    List.mem_toFinset.mpr (CNF.mem_distinctVars.mp (List.mem_toFinset.mp hv))
  have h1 : φ.distinctVars.length ≤ φ.vars.length := by
    rw [← List.toFinset_card_of_nodup (CNF.nodup_distinctVars φ)]
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le φ.vars)
  exact h1.trans (SAT.length_vars_le φ)

theorem length_slotPref_le (n k : ℕ) (stateBits : List Bool) (s : ℕ) :
    (slotPref n k stateBits s).length ≤ k := by
  unfold slotPref
  exact (List.length_take_le ..)

theorem length_slotPref_eq {n k : ℕ} {stateBits : List Bool} {S s : ℕ}
    (hkn : k ≤ n) (hs : s < S) (hst : stateBits.length = S * n) :
    (slotPref n k stateBits s).length = k := by
  unfold slotPref
  have hdrop : (stateBits.drop (s * n)).length ≥ n := by
    rw [List.length_drop, hst]
    have hmul := Nat.mul_le_mul_right n (show s + 1 ≤ S by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  rw [List.length_take, List.length_take, min_eq_left hdrop, min_eq_left hkn]

theorem length_bfsCandidates (n k S : ℕ) (stateBits : List Bool) :
    (bfsCandidates n k S stateBits).length = 2 * S := by
  unfold bfsCandidates
  rw [List.length_flatMap]
  have hmap : List.map (fun s => ([slotPref n k stateBits s ++ [false],
      slotPref n k stateBits s ++ [true]] : List (List Bool)).length) (List.range S) =
      List.replicate S 2 := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp
  change (List.map (fun s => ([slotPref n k stateBits s ++ [false],
      slotPref n k stateBits s ++ [true]] : List (List Bool)).length) (List.range S)).sum = 2 * S
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

theorem bfsCandidates_getElem_even {n k S : ℕ} {stateBits : List Bool} {p : ℕ}
    (hp : p < S) :
    (bfsCandidates n k S stateBits)[2 * p]'(by rw [length_bfsCandidates]; omega) =
      slotPref n k stateBits p ++ [false] := by
  have hgen : ∀ (S' : ℕ) (_ : p < S'),
      ((List.range S').flatMap fun s =>
        [slotPref n k stateBits s ++ [false], slotPref n k stateBits s ++ [true]])[2 * p]'(by
          have hlen : ((List.range S').flatMap fun s =>
              [slotPref n k stateBits s ++ [false], slotPref n k stateBits s ++ [true]]).length =
              2 * S' := length_bfsCandidates n k S' stateBits
          omega) = slotPref n k stateBits p ++ [false] := by
    intro S'
    induction S' with
    | zero => intro h0; cases h0
    | succ S' ih =>
      intro hlt
      have hlen : ((List.range S').flatMap fun s =>
          [slotPref n k stateBits s ++ [false], slotPref n k stateBits s ++ [true]]).length =
          2 * S' := length_bfsCandidates n k S' stateBits
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hp' | rfl
      · rw [List.getElem_append_left (by rw [hlen]; omega)]
        exact ih hp'
      · rw [List.getElem_append_right (by rw [hlen])]
        simp [hlen]
  exact hgen S hp

theorem bfsCandidates_getElem_odd {n k S : ℕ} {stateBits : List Bool} {p : ℕ}
    (hp : p < S) :
    (bfsCandidates n k S stateBits)[2 * p + 1]'(by rw [length_bfsCandidates]; omega) =
      slotPref n k stateBits p ++ [true] := by
  have hgen : ∀ (S' : ℕ) (_ : p < S'),
      ((List.range S').flatMap fun s =>
        [slotPref n k stateBits s ++ [false], slotPref n k stateBits s ++ [true]])[2 * p + 1]'(by
          have hlen : ((List.range S').flatMap fun s =>
              [slotPref n k stateBits s ++ [false], slotPref n k stateBits s ++ [true]]).length =
              2 * S' := length_bfsCandidates n k S' stateBits
          omega) = slotPref n k stateBits p ++ [true] := by
    intro S'
    induction S' with
    | zero => intro h0; cases h0
    | succ S' ih =>
      intro hlt
      have hlen : ((List.range S').flatMap fun s =>
          [slotPref n k stateBits s ++ [false], slotPref n k stateBits s ++ [true]]).length =
          2 * S' := length_bfsCandidates n k S' stateBits
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hp' | rfl
      · rw [List.getElem_append_left (by rw [hlen]; omega)]
        exact ih hp'
      · rw [List.getElem_append_right (by rw [hlen]; omega)]
        simp [hlen]
  exact hgen S hp

theorem getElem_bfsCandidates_length_eq {n k S : ℕ} {stateBits : List Bool}
    (hkn : k ≤ n) (hst : stateBits.length = S * n) {c : List Bool}
    (hc : c ∈ bfsCandidates n k S stateBits) :
    c.length = k + 1 := by
  unfold bfsCandidates at hc
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨s, hs, rfl | rfl⟩ := hc
  · simp [length_slotPref_eq hkn hs hst]
  · simp [length_slotPref_eq hkn hs hst]

theorem computableInPolyTime_unaryPrefixCodes {α : Type} {enc : α ↪ List Bool}
    {base k : α → ℕ}
    (hbase : ComputableInPolyTime base enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => unaryPrefixCodes (base a) (k a)) enc (encList encGateCode) := by
  rw [show (fun a => unaryPrefixCodes (base a) (k a)) =
    fun a => (List.range (k a)).map fun i => (false, base a + i, []) from
      funext fun _ => unaryPrefixCodes_eq _ _]
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hk) ?_
  have ha : ComputableInPolyTime (fun p : α × ℕ => p.1) (encPair enc encUnary) enc := .fst _ _
  have hi : ComputableInPolyTime (fun p : α × ℕ => p.2) (encPair enc encUnary) encUnary := .snd _ _
  exact (ComputableInPolyTime.const false).prod
    (((hbase.comp ha).unary_add' hi).prod (.const []))

theorem two_mul_log_error_bound {Q n : ℕ} {δ₀ : ℝ}
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2) (hQ : 0 < Q) :
    (2 * (n : ℝ)) * (Q : ℝ) *
      (1 - 2 * δ₀ ^ 2) ^ (Nat.ceil (1 / (2 * δ₀ ^ 2)) * (Nat.log 2 (Q * (n + 1)) + 7)) ≤
      1 / 32 := by
  set m := Nat.log 2 (Q * (n + 1)) + 7
  have herr := one_sub_two_mul_sq_pow_le_inv_two_pow hδ0 hδ1 m
  have hlt : Q * (n + 1) < 2 ^ (Nat.log 2 (Q * (n + 1)) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) _
  have h2m : 64 * (Q * (n + 1)) ≤ 2 ^ m := by
    have hpow : 2 ^ m = 64 * 2 ^ (Nat.log 2 (Q * (n + 1)) + 1) := by
      simp only [m, show Nat.log 2 (Q * (n + 1)) + 7 =
        (Nat.log 2 (Q * (n + 1)) + 1) + 6 by omega, pow_add]
      ring
    omega
  have hmulR : (32 : ℝ) * (2 * (n : ℝ) * (Q : ℝ)) ≤ (2 ^ m : ℝ) := by
    have h2mR : (64 : ℝ) * ((Q : ℝ) * ((n : ℝ) + 1)) ≤ (2 : ℝ) ^ m := by exact_mod_cast h2m
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity, show (0 : ℝ) ≤ (Q : ℝ) by positivity]
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  calc (2 * (n : ℝ)) * (Q : ℝ) * (1 - 2 * δ₀ ^ 2) ^ (Nat.ceil (1 / (2 * δ₀ ^ 2)) * m)
      ≤ (2 * (n : ℝ)) * (Q : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
        gcongr
    _ ≤ ((2 : ℝ) ^ m / 32) * ((2 : ℝ) ^ m)⁻¹ := by
        gcongr
        linarith
    _ = 1 / 32 := by field_simp

theorem one_sub_le_pow_two_mul {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    1 - (2 * (n : ℝ)) * a ≤ (1 - a) ^ (2 * n) := by
  have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -a) (2 * n)
  push_cast at hbern
  rw [sub_eq_add_neg, sub_eq_add_neg]
  linarith

/-- Equation lemma for `allEnumBitsLe`. -/
theorem allEnumBitsLe_eq (B : ℕ) :
    allEnumBitsLe B = (List.range (B + 1)).flatMap Cslib.BitString.enumList := rfl

/-- Equation lemma for `pickWordMax`. -/
theorem pickWordMax_eq (acc : Option (List Bool)) (cand : List Bool) :
    pickWordMax acc cand =
      match acc with
      | none => some cand
      | some cur => if Cslib.BitString.wordLt cur cand then some cand else some cur := rfl

/-- Equation lemma for `slotPref`. -/
theorem slotPref_eq (n k : ℕ) (stateBits : List Bool) (s : ℕ) :
    slotPref n k stateBits s = ((stateBits.drop (s * n)).take n).take k := rfl

/-- Equation lemma for `bfsQueryYs`. -/
theorem bfsQueryYs_eq (n S : ℕ) (inBits : List Bool) :
    bfsQueryYs n S inBits =
      let x := inBits.take n
      let k := ((inBits.drop n).take n).count true
      let stateBits := inBits.drop (2 * n)
      let cands := bfsCandidates n k S stateBits
      let φ := cnfDecoder.decode x
      let M := satPadLen n
      cands.map fun b => encCNF (padCNFTo (assignPrefix φ b) M) := rfl

/-- Equation lemma for `bfsPrepFn`. -/
theorem bfsPrepFn_eq (C : ℕ) (t : ℕ → ℕ) (n : ℕ) (inBits : List Bool) :
    bfsPrepFn C t n inBits =
      let progs := logProgs C n
      let ys := bfsQueryYs n (logProgsLen C n) inBits
      let M := satPadLen n
      let W := max 2 (M + t M)
      let K := t M
      ((progs.flatMap fun P =>
        ys.map fun y =>
          simQueryInp W K (parseSimCircuit P y (t M) (max 2 M) W K).2 y)).flatten := rfl

/-- Equation lemma for `bfsSelSlot`. -/
theorem bfsSelSlot_eq (n S : ℕ) (cands : List (List Bool)) (cBits aBits : List Bool) (p : ℕ) :
    bfsSelSlot n S cands cBits aBits p =
      let baseIdx := p * (2 * S)
      let accepted := ((List.range (2 * S)).filter fun j =>
        cBits.getD (baseIdx + j) false && aBits.getD (baseIdx + j) false).map fun j =>
          cands.getD j []
      match accepted.foldl pickWordMax none with
      | none => List.replicate n false
      | some b => (b ++ List.replicate n false).take n := rfl

/-- Equation lemma for `bfsSelFn`. -/
theorem bfsSelFn_eq (C n : ℕ) (selIn : List Bool) :
    bfsSelFn C n selIn =
      let S := logProgsLen C n
      let inW := 2 * n + S * n
      let inBits := selIn.take inW
      let x := inBits.take n
      let k := ((inBits.drop n).take n).count true
      let stateBits := (inBits.drop (2 * n)).take (S * n)
      let cBits := (selIn.drop inW).take (S * (2 * S))
      let aBits := (selIn.drop (inW + S * (2 * S))).take (S * (2 * S))
      let φ := cnfDecoder.decode x
      if decide (encCNF φ = x ∧ k < φ.distinctVars.length) then
        let cands := bfsCandidates n k S stateBits
        ((List.range S).map (bfsSelSlot n S cands cBits aBits)).flatten
      else
        (stateBits ++ List.replicate (S * n) false).take (S * n) := rfl

/-- Equation lemma for `bfsFinalFn`. -/
theorem bfsFinalFn_eq (C n : ℕ) (finIn : List Bool) :
    bfsFinalFn C n finIn =
      let S := logProgsLen C n
      let x := finIn.take n
      let stateBits := finIn.drop n
      let φ := cnfDecoder.decode x
      let ok := decide (encCNF φ = x) &&
        (List.range S).any fun p =>
          evalDistinctVars φ (((stateBits.drop (p * n)).take n).take φ.distinctVars.length)
      [ok] := rfl

end Papers.arxiv_2510_01953



